#include <boost/algorithm/string.hpp>
#include <regex>
#include <utility>

#include "log.h"
#include "nextpnr.h"
#include "util.h"

#define HIMBAECHEL_CONSTIDS "uarch/gowin/constids.inc"
#include "himbaechel_constids.h"
#include "himbaechel_helpers.h"

#include "cst.h"
#include "gowin.h"

NEXTPNR_NAMESPACE_BEGIN

struct GowinCstReader
{
    Context *ctx;
    std::istream &in;

    GowinCstReader(Context *ctx, std::istream &in) : ctx(ctx), in(in) {};

    const PadInfoPOD *pinLookup(const PadInfoPOD *list, const size_t len, const IdString idx)
    {
        for (size_t i = 0; i < len; i++) {
            const PadInfoPOD *pin = &list[i];
            if (IdString(pin->package_pin) == idx) {
                return pin;
            }
        }
        return nullptr;
    }

    Loc getLoc(std::smatch match, int maxX, int maxY)
    {
        int col = std::stoi(match[2]);
        int row = 1; // Top
        std::string side = match[1].str();
        if (side == "R") {
            row = col;
            col = maxX;
        } else if (side == "B") {
            row = maxY;
        } else if (side == "L") {
            row = col;
            col = 1;
        }
        int z = match[3].str()[0] - 'A' + BelZ::IOBA_Z;
        return Loc(col - 1, row - 1, z);
    }

    std::vector<CellInfo *> findCellsForConstraint(const std::string &pattern, bool allow_wildcard)
    {
        CellInfo *exact = ctx->getCellForPinConstraint(pattern);
        if (exact != nullptr) {
            return {exact};
        }
        std::vector<CellInfo *> matches;
        if (!allow_wildcard ||
            (pattern.find('*') == std::string::npos && pattern.find('?') == std::string::npos)) {
            return matches;
        }
        auto match_regex = [&](const std::string &pat, bool append_yosys_ff_suffix) {
            std::string re_str;
            re_str.reserve(pat.size() * 2 + 32);
            for (char c : pat) {
                if (c == '*') {
                    re_str += ".*";
                } else if (c == '?') {
                    re_str += '.';
                } else if (c == '/') {
                    // Gowin CST uses '/' hierarchy separators while Yosys flattens with '.'
                    re_str += "[./]";
                } else if (std::string(".+()[]{}^$|\\").find(c) != std::string::npos) {
                    re_str += '\\';
                    re_str += c;
                } else {
                    re_str += c;
                }
            }
            if (append_yosys_ff_suffix) {
                re_str += "(?:_(?:s[0-9]+|DFF[A-Z0-9]*_Q))?";
            }
            std::regex pat_re(re_str);
            for (auto &cell : ctx->cells) {
                const std::string &cname = cell.first.str(ctx);
                if (cname.rfind("$nextpnr_", 0) == 0) {
                    continue;
                }
                if (std::regex_match(cname, pat_re)) {
                    matches.push_back(cell.second.get());
                }
            }
        };
        match_regex(pattern, false);
        // Synplify CST constraints often suffix FF names with `_s1` while Yosys uses `_DFF*_Q`.
        static const std::regex syn_suffix_re("^(.*)_s[0-9]+$");
        std::smatch syn_match;
        if (matches.empty() && std::regex_match(pattern, syn_match, syn_suffix_re)) {
            match_regex(syn_match[1].str(), true);
        }
        return matches;
    }

    BelId getConstrainedHCLKBel(std::smatch match, int maxX, int maxY)
    {
        int idx = std::stoi(match[3]);
        int bel_z = BelZ::CLKDIV_0_Z + 2 * idx;

        std::string side = match[2].str();
        bool lr = (side == "LEFT") || (side == "RIGHT");
        int y_coord = (side == "BOTTOM") ? maxY - 1 : 0;
        int x_coord = (side == "RIGHT") ? maxX - 1 : 0;

        for (auto &bel : ctx->getBelsInBucket(ctx->getBelBucketForCellType(id_CLKDIV))) {
            auto this_loc = ctx->getBelLocation(bel);
            if (lr && this_loc.x == x_coord && this_loc.z == bel_z && this_loc.y != 0 &&
                this_loc.y != maxY - 1) // left or right side
                return bel;
            else if (!lr && this_loc.y == y_coord && this_loc.z == bel_z) // top or bottom side
                return bel;
        }
        return BelId();
    }

    void resolvePinBel(const std::string &pin_str, const std::regex &iobelre, IdStringList &out_bel)
    {
        std::smatch match_pinloc;
        IdString pinname = ctx->id(pin_str);
        const PadInfoPOD *belname =
                pinLookup(ctx->package_info->pads.get(), ctx->package_info->pads.ssize(), pinname);
        if (belname != nullptr) {
            out_bel = IdStringList::concat(IdString(belname->tile), IdString(belname->bel));
            return;
        }
        if (std::regex_match(pin_str, match_pinloc, iobelre)) {
            Loc loc = getLoc(match_pinloc, ctx->getGridDimX(), ctx->getGridDimY());
            BelId bel = ctx->getBelByLocation(loc);
            if (bel == BelId()) {
                log_error("Pin %s not found (TRBL style).\n", pinname.c_str(ctx));
            }
            out_bel = IdStringList::parse(ctx, ctx->nameOfBel(bel));
            return;
        }
        log_error("Pin %s not found (pin# style)\n", pinname.c_str(ctx));
    }

    bool run(void)
    {
        pool<std::pair<IdString, IdStringList>> constrained_cells;
        auto debug_cell = [this, &constrained_cells](IdString cellId, IdStringList belId) {
            if (ctx->debug) {
                constrained_cells.insert(std::make_pair(cellId, belId));
            }
        };
        pool<IdString> adc_ios; // bus#/X#Y#

        log_info("Reading constraints...\n");
        try {
            // If two locations are specified separated by commas (for differential I/O buffers),
            // only the first location is actually recognized and used.
            // And pin A will be Positive and pin B will be Negative in any case.
            std::regex iobre = std::regex("IO_LOC +\"([^\"]+)\" +([^ ,;]+)(, *[^ ;]+)? *;.*[\\s\\S]*");
            std::regex portre = std::regex("IO_PORT +\"([^\"]+)\" +([^;]+;).*[\\s\\S]*");
            std::regex port_attrre = std::regex("([^ =;]+=[^ =;]+) *([^;]*;)");
            std::regex iobelre = std::regex("IO([TRBL])([0-9]+)\\[?([A-Z])\\]?");
            std::regex inslocre =
                    std::regex("INS_LOC +\"([^\"]+)\" +R([0-9]+)C([0-9]+)(?:\\[([0-9])\\]\\[([AB])\\])? *;.*[\\s\\S]*");
            std::regex plllocre =
                    std::regex("INS_LOC +\"([^\"]+)\" +PLL_([LR])\\[([0-9]+)\\] *;.*[\\s\\S]*");
            std::regex hclkre =
                    std::regex("INS_LOC +\"([^\"]+)\" +(TOP|RIGHT|BOTTOM|LEFT)SIDE\\[([0,1])\\] *;*[\\s\\S]*");
            std::regex clockre = std::regex("CLOCK_LOC +\"([^\"]+)\" +BUF([GS])(\\[([0-7])\\])?[^;]*;.*[\\s\\S]*");
            std::regex adcre = std::regex("USE_ADC_SRC +bus([0-9]) +IO([TRBL])([0-9]+) *;.*[\\s\\S]*");
            std::smatch match, match_attr;
            std::string line, pinlines[2];
            std::vector<IdStringList> constrained_clkdivs;
            enum
            {
                ioloc,
                ioport,
                insloc,
                pllloc,
                clock,
                hclk,
                adc
            } cst_type;

            while (!in.eof()) {
                std::getline(in, line);
                boost::trim_right(line);
                if (line.empty()) {
                    continue;
                }

                cst_type = ioloc;
                if (!std::regex_match(line, match, iobre)) {
                    if (std::regex_match(line, match, portre)) {
                        cst_type = ioport;
                    } else if (std::regex_match(line, match, clockre)) {
                        cst_type = clock;
                    } else if (std::regex_match(line, match, plllocre)) {
                        cst_type = pllloc;
                    } else if (std::regex_match(line, match, inslocre)) {
                        cst_type = insloc;
                    } else if (std::regex_match(line, match, hclkre)) {
                        cst_type = hclk;
                    } else if (std::regex_match(line, match, adcre)) {
                        cst_type = adc;
                    } else {
                        if ((!line.empty()) && (line.rfind("//", 0) == std::string::npos)) {
                            log_warning("Invalid constraint: %s\n", line.c_str());
                        }
                        continue;
                    }
                }

                IdString net = ctx->id(match[1]);
                const bool constrains_cell = cst_type != clock && cst_type != adc;
                const bool allow_wildcard = (cst_type == insloc || cst_type == pllloc);
                std::vector<CellInfo *> matched_cells;
                CellInfo *ci = nullptr;
                if (constrains_cell) {
                    matched_cells = findCellsForConstraint(match[1].str(), allow_wildcard);
                    if (matched_cells.empty()) {
                        log_info("Cell %s not found\n", net.c_str(ctx));
                        continue;
                    }
                    ci = matched_cells[0];
                }
                switch (cst_type) {
                case adc: { // USE_ADC_SRC bus# IOLOC
                    int col = std::stoi(match[3]);
                    int row = 1; // Top
                    std::string side = match[2].str();
                    if (side == "R") {
                        row = col;
                        col = ctx->getGridDimX();
                    } else if (side == "B") {
                        row = ctx->getGridDimY();
                    } else if (side == "L") {
                        row = col;
                        col = 1;
                    }
                    adc_ios.insert(ctx->idf("%d/X%dY%d", std::stoi(match[1]), col - 1, row - 1));
                } break;
                case clock: { // CLOCK_LOC name BUFG|S=#
                    std::string which_clock = match[2];
                    std::string lw = match[4];
                    int lw_idx = -1;
                    if (lw.length() > 0) {
                        lw_idx = atoi(lw.c_str());
                        log_info("lw_idx:%d\n", lw_idx);
                    }
                    if (which_clock.at(0) == 'S') {
                        auto ni = ctx->nets.find(net);
                        if (ni == ctx->nets.end()) {
                            log_info("Net %s not found\n", net.c_str(ctx));
                            continue;
                        }
                        ni->second->attrs[id_LONGWIRE] = Property(lw_idx);
                        if (ctx->debug) {
                            log_info("Mark net '%s' as LONGWIRE (%d)\n", net.c_str(ctx), lw_idx);
                        }
                    } else {
                        auto ni = ctx->nets.find(net);
                        if (ni == ctx->nets.end()) {
                            log_info("Net %s not found\n", net.c_str(ctx));
                            continue;
                        }
                        if (ctx->debug) {
                            log_info("Mark net '%s' as CLOCK\n", net.c_str(ctx));
                        }
                        // XXX YES for now. May be put the number here
                        ni->second->attrs[id_CLOCK] = Property(std::string("YES"));
                    }
                } break;
                case ioloc: { // IO_LOC name pin[, pin_n]
                    pinlines[0] = match[2];

                    if (match[3].length() > 0) {
                        pinlines[1] = std::regex_replace(match[3].str(), std::regex("^, *"), "");
                        CellInfo *n_cell = nullptr;
                        if (std::regex_search(ci->name.str(ctx), std::regex("_p$"))) {
                            std::string tmp = std::regex_replace(ci->name.str(ctx), std::regex("_p$"), "_n");
                            n_cell = ctx->getCellForPinConstraint(tmp);
                        }
                        if (n_cell != nullptr) {
                            CellInfo *io_cells[2] = {ci, n_cell};
                            for (int iter = 0; iter < 2; iter++) {
                                IdStringList bel;
                                resolvePinBel(pinlines[iter], iobelre, bel);
                                io_cells[iter]->setAttr(IdString(ID_BEL), bel.str(ctx));
                                debug_cell(io_cells[iter]->name, bel);
                            }
                        } else {
                            // Single-ended RTL port paired with a differential pin pair P,N in CST
                            IdStringList bel_p, bel_n;
                            resolvePinBel(pinlines[0], iobelre, bel_p);
                            resolvePinBel(pinlines[1], iobelre, bel_n);
                            ci->setAttr(IdString(ID_BEL), bel_p.str(ctx));
                            ci->setAttr(id_DIFF_N_BEL, bel_n.str(ctx));
                            debug_cell(ci->name, bel_p);
                        }
                    } else {
                        IdStringList bel;
                        resolvePinBel(pinlines[0], iobelre, bel);
                        ci->setAttr(IdString(ID_BEL), bel.str(ctx));
                        debug_cell(ci->name, bel);
                    }
                } break;
                case pllloc: { // INS_LOC name PLL_L[n] / PLL_R[n]
                    bool want_left = (match[2].str() == "L");
                    size_t idx = static_cast<size_t>(std::stoi(match[3]));
                    int half_x = ctx->getGridDimX() / 2;
                    std::vector<BelId> pll_bels;
                    for (BelId bel : ctx->getBels()) {
                        if (!ctx->getBelType(bel).in(id_rPLL, id_PLLVR, id_PLLA) ||
                            !ctx->isValidBelForCellType(ctx->getBelType(bel), bel)) {
                            continue;
                        }
                        Loc loc = ctx->getBelLocation(bel);
                        if ((want_left && loc.x < half_x) || (!want_left && loc.x >= half_x)) {
                            pll_bels.push_back(bel);
                        }
                    }
                    std::sort(pll_bels.begin(), pll_bels.end(), [this](BelId a, BelId b) {
                        Loc la = ctx->getBelLocation(a), lb = ctx->getBelLocation(b);
                        return std::tie(la.y, la.x) < std::tie(lb.y, lb.x);
                    });
                    if (idx >= pll_bels.size()) {
                        log_error("PLL_%s[%zu] out of range (%zu available)\n", match[2].str().c_str(), idx,
                                  pll_bels.size());
                    }
                    std::string bel_str = ctx->getBelName(pll_bels[idx]).str(ctx);
                    for (CellInfo *target : matched_cells) {
                        target->setAttr(id_BEL, bel_str);
                        debug_cell(target->name, ctx->getBelName(pll_bels[idx]));
                    }
                } break;
                case insloc: { // INS_LOC name R#C#[#[AB]]
                    int row = std::stoi(match[2]) - 1;
                    int col = std::stoi(match[3]) - 1;
                    if (row < 0 || row >= ctx->getGridDimY() || col < 0 || col >= ctx->getGridDimX()) {
                        log_error("INS_LOC R%sC%s out of chip bounds\n", match[2].str().c_str(),
                                  match[3].str().c_str());
                    }
                    IdString reg_name = match[4].length() > 0
                                                ? ctx->idf("INS_LOC_R%dC%d_%s_%s", row + 1, col + 1,
                                                           match[4].str().c_str(), match[5].str().c_str())
                                                : ctx->idf("INS_LOC_R%dC%d", row + 1, col + 1);
                    if (!ctx->region.count(reg_name)) {
                        ctx->createRectangularRegion(reg_name, col, row, col, row);
                        if (match[4].length() > 0) {
                            int cls = std::stoi(match[4].str());
                            int slice_idx = cls * 2 + (match[5].str() == "B" ? 1 : 0);
                            Region *reg = ctx->region[reg_name].get();
                            pool<BelId> filtered;
                            for (BelId bel : reg->bels) {
                                int z = ctx->getBelLocation(bel).z;
                                if (z == slice_idx * 2 || z == slice_idx * 2 + 1 ||
                                    (slice_idx < 6 && z == BelZ::ALU0_Z + slice_idx)) {
                                    filtered.insert(bel);
                                }
                            }
                            if (filtered.empty()) {
                                log_error("No logic BEL found at R%dC%d[%s][%s]\n", row + 1, col + 1,
                                          match[4].str().c_str(), match[5].str().c_str());
                            }
                            reg->bels = std::move(filtered);
                        }
                    }
                    Region *reg = ctx->region[reg_name].get();
                    for (CellInfo *target : matched_cells) {
                        bool has_valid_bel = false;
                        for (BelId bel : reg->bels) {
                            if (ctx->isValidBelForCellType(target->type, bel)) {
                                has_valid_bel = true;
                                break;
                            }
                        }
                        if (!has_valid_bel) {
                            log_error("No valid BEL for cell %s (%s) at INS_LOC R%dC%d\n", ctx->nameOf(target),
                                      target->type.c_str(ctx), row + 1, col + 1);
                        }
                        target->region = reg;
                    }
                } break;
                case hclk: {
                    IdString cell_type = ci->type;
                    if (cell_type != id_CLKDIV) {
                        log_error("Unsupported or invalid cell type %s for hclk\n", cell_type.c_str(ctx));
                    }
                    BelId hclk_bel = getConstrainedHCLKBel(match, ctx->getGridDimX(), ctx->getGridDimY());
                    if (hclk_bel != BelId()) {
                        auto hclk_bel_name = ctx->getBelName(hclk_bel);
                        if (std::find(constrained_clkdivs.begin(), constrained_clkdivs.end(), hclk_bel_name) !=
                            constrained_clkdivs.end()) {
                            log_error("Only one CLKDIV can be placed at %sSIDE[%s]\n", match[2].str().c_str(),
                                      match[3].str().c_str());
                        }
                        constrained_clkdivs.push_back(hclk_bel_name);
                        ci->setAttr(id_BEL, ctx->getBelName(hclk_bel).str(ctx));
                        debug_cell(ci->name, ctx->getBelName(hclk_bel));
                    } else {
                        log_error("No Bel of type CLKDIV found at constrained location %sSIDE[%s]\n",
                                  match[2].str().c_str(), match[3].str().c_str());
                    }
                } break;
                default: { // IO_PORT attr=value
                    std::string attr_val = match[2];
                    while (std::regex_match(attr_val, match_attr, port_attrre)) {
                        std::string attr = "&";
                        attr += match_attr[1];
                        boost::algorithm::to_upper(attr);
                        ci->setAttr(ctx->id(attr), 1);
                        attr_val = match_attr[2];
                    }
                }
                }
            }
            if (ctx->debug) {
                for (auto &cell : constrained_cells) {
                    log_info("Cell %s is constrained to %s\n", cell.first.c_str(ctx), cell.second.str(ctx).c_str());
                }
                if (!adc_ios.empty()) {
                    log_info("ADC iobufs:\n");
                    for (auto &bus_io : adc_ios) {
                        log_info("  bus %s\n", bus_io.c_str(ctx));
                    }
                }
            }
            if (!adc_ios.empty()) {
                for (auto &cell : ctx->cells) {
                    auto &ci = *cell.second;

                    if (is_adc(&ci)) {
                        int idx = 0;
                        for (auto &bus_io : adc_ios) {
                            ci.setAttr(ctx->idf("ADC_IO_%d", idx), bus_io.str(ctx));
                            ++idx;
                        }
                    }
                }
            }
            return true;
        } catch (log_execution_error_exception) {
            return false;
        }
    }
};

static void add_sip_constraints(Context *ctx, const Extra_package_data_POD *extra)
{
    for (auto cst : extra->cst) {
        auto it = ctx->cells.find(IdString(cst.net));
        if (it == ctx->cells.end()) {
            log_info("Cell %s not found\n", IdString(cst.net).c_str(ctx));
            continue;
        }
        Loc loc = Loc(cst.col, cst.row, cst.bel);
        BelId bel = ctx->getBelByLocation(loc);
        if (bel == BelId()) {
            log_error("Pin not found.\n");
        }
        it->second->setAttr(IdString(ID_BEL), std::string(ctx->nameOfBel(bel)));

        if (cst.iostd > 0) {
            std::string attr = "&IO_TYPE=";
            attr += IdString(cst.iostd).c_str(ctx);
            boost::algorithm::to_upper(attr);
            it->second->setAttr(ctx->id(attr), 1);
        }
    }
}

bool gowin_apply_constraints(Context *ctx, std::istream &in)
{
    // implicit constraints from SiP pins
    if (!ctx->package_info->extra_data.is_null()) {
        const Extra_package_data_POD *extra =
                reinterpret_cast<const Extra_package_data_POD *>(ctx->package_info->extra_data.get());
        add_sip_constraints(ctx, extra);
    }

    GowinCstReader reader(ctx, in);
    return reader.run();
}

NEXTPNR_NAMESPACE_END
