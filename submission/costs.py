"""Cost script: Flexible 2D-Tiled Complete K_B^(3) Woodruff-Yekhanin 2-server PIR (wy-kb3-tile-flex, rules.md rev 6.4).

Standard library only, exact integers, deterministic. Generalizes accepted wy-kb3-tile (7ee47404) to:
  1. Fermat-factor inner block size m = 2^{s_m} * d_m >= 4 (d_m = 1 or 2^{k_m} + 1) and word size
     b = 2^{s_b} * d_b >= 1 (d_b = 1 or 2^{k_b} + 1), decoded from index i in [0, H*m^3*b) via exact
     zero-ODC Fermat-step constant-divisor restoring division build_divmod_2kp1;
  2. Balanced K-chunk partitioning of m into r_hi = m mod K chunks of width g_hi = floor(m/K) + 1 and
     K - r_hi chunks of width g_lo = floor(m/K) >= 2 (Q_G = r_hi * 2^{g_hi} + (K - r_hi) * 2^{g_lo});
  3. Descending-size sub-table storage layout (all P_pairs * K^2 chunk-pair sub-tables sorted in
     descending order of power-of-two size 2^{g_a + g_b}), proving EVERY sub-table base offset is a
     compile-time multiple of its own power-of-two size (strictly 0 addressing gates!);
  4. Recursive zero-ODC general gated one-hot decoder build_gated_onehot_gen(m) and exact (b - 1)-mux
     binary tree build_mux_tree_gen(b) (exact 3*(b - 1) gates, G_R = 3*B*m*b + 2*b - 3).

Parameters: integers B >= 8, m = 2^{s_m} * d_m >= 4, b = 2^{s_b} * d_b >= 1 (d_m, d_b in {1} U {2^k + 1 : k >= 1}),
and K >= 1 with floor(m / K) >= 2, putting H = C(B, 3), P_pairs = C(B, 2), eb = (B - 2) * m * b, subject to
w / 2 < eb <= w (16,384 < eb <= 32,768, guaranteeing r_blk = 1 unconditionally by 2 * eb > w and zero final suffix):
    n_0 = H * m^3 * b
    per server (both identical):
      S  = (P_pairs * Q_G^2 - 1) * w + eb,
      R  = B_blk = P_pairs * K^2,
      U  = P_pairs * K^2 * eb,
      GA = B * m * b * (C(B - 1, 2) * K^2 - 1),
      GP = 3 * H * m * b * (Q_G - K - m) * (Q_G - K),
      Cq = B * m,
      Ca = B * m * b
    client:
      GQ = GQ_flex(B, m, b) (exact reachable gate count of build_query_flex)
      GR = 3 * B * m * b + 2 * b - 3
    errors: perfect correctness (kc = p), perfect one-server privacy (kp = p).

Headline point at n = 10^10 bits: k102_m17_b12_K2 (B = 102, m = 17, b = 12, K = 2 [1x9 + 1x8], eb = 20,400, pad),
achieving W = 1,095,452,664, S = 99.555T, C = 22,542, L = 75,239, P = 159.84T,
NEW #1 W*C = 2.4694e13 (-19.22% vs 7ee47404) and NEW #1 W*L = 8.2421e13 (-12.58% vs 7ee47404)!
"""
from itertools import combinations
from math import comb

W = 32768
ZERO, ONE = -1, -2
class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

    # ----- construction -------------------------------------------------------------------------------
    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:                  # reduce to a function of one wire
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)        # a = NOT x, b = x
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)        # a = x, b = NOT x
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:                                       # canonical order: swap arguments
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):   # depends on one argument only
            if table == 0b1100: return a                          # f = x
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    # ----- measurement ----------------------------------------------------------------------------------
    def size(self, outputs):
        """Gates reachable from the outputs (unused gates are not part of the circuit)."""
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]


def bits_of(value, width):
    return [(value >> p) & 1 for p in range(width)]          # least significant first


def from_bits(bits):
    return sum(b << p for p, b in enumerate(bits))


def add_constant(c, x, const, width):
    """x (list of wires, LSB first) + const mod 2^width; returns (sum wires, carry out wire)."""
    carry, out = ZERO, []
    for p in range(width):
        k = (const >> p) & 1
        xp = x[p] if p < len(x) else ZERO
        if k == 0:
            out.append(c.XOR(xp, carry)); carry = c.AND(xp, carry)
        else:
            out.append(c.XNOR(xp, carry)); carry = c.OR(xp, carry)
    return out, carry



IV_CAP = 8
BLOCK_CAP = 4


def _max_masked_on_interval(a, b, clear_mask):
    """Exact maximum of (x & ~clear_mask) over all integers x in [a, b]."""
    if clear_mask == 0:
        return b
    best = b & ~clear_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~clear_mask
                if v > best:
                    best = v
    return best


def _check_multistep_r4b(p, t, j, const, cap_t):
    """True iff for every s in [const, cap_t) with carry c_{j-1} == 0, shifting y = s - const by +2^j
    preserves every downstream comparison [y_k >= C(p - k, t - k)] = 1 and every y_k mod 2^j until
    bit j is dropped (rem_w <= j or state t = 0 is reached)."""
    low = const & ((1 << j) - 1)
    if low == 0:
        return False
    s_min = (const & ~((1 << j) - 1)) + (1 << j)
    if s_min + (1 << j) < cap_t:
        return False
    lo = s_min - const
    hi = min(cap_t - 1, s_min + low - 1) - const
    if hi >= (1 << j):
        return False
    pp, tt = p - 1, t - 1
    while tt >= 1 and pp >= 0:
        c_next = comb(pp, tt)
        if lo < c_next or hi >= (1 << j):
            return False
        if tt == 1:
            return True
        rc_next = comb(pp, tt - 1)
        rw_next = max(1, (rc_next - 1).bit_length()) if rc_next > 1 else 0
        if rw_next <= j:
            return True
        lo -= c_next
        hi -= c_next
        pp -= 1
        tt -= 1
    return False


def build_unrank_state(c, s_wires, m, D=3, _trace_out=None, _branch_counts=None):
    """Uniform structural circuit for unrank_subset at every (m, D) (no size-capped pruning).

    Maintains physical state flags T ONLY for t in {1..D} (no dead tau_0 gate) together with a sound
    per-true-state interval over-approximation `bus_iv[t*]` (t* in {0..D}) and exact pending Rule-4b
    shift set `pending_shifts[t*]` (with at most one active shift per path: Rule 3 is gated on
    `not pending_shifts.get(t)`, while Rule 4b at `(p, t, j)` is eligible iff every pending shift
    `j1 in pending_shifts[t]` satisfies either `j1 >= rem_w and j < j1` or `j1 == j and carries[j][1] == 1`),
    satisfying the whole-range simulation invariant (I1)-(I3) of proof.md §4.3.
    """
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    def merge_iv_c(iv):
        if not iv:
            return []
        iv = sorted(iv)
        out = [list(iv[0])]
        for a, b in iv[1:]:
            if a <= out[-1][1] + 1:
                if b > out[-1][1]:
                    out[-1][1] = b
            else:
                out.append([a, b])
        res = [(a, b) for a, b in out]
        if len(res) > IV_CAP:
            _hit("iv_hull_collapse")
            return [(res[0][0], res[-1][1])]
        return res

    def mod_iv_c(iv, mod):
        out = []
        for a, b in iv:
            if b - a + 1 >= mod:
                return [(0, mod - 1)]
            ra, rb = a % mod, b % mod
            if ra <= rb:
                out.append((ra, rb))
            else:
                out.append((ra, mod - 1))
                out.append((0, rb))
        return merge_iv_c(out)

    def split_blocks_c(iv, width, fn):
        out = []
        step = 1 << width
        for a, b in iv:
            k, ke = a >> width, b >> width
            if ke - k > BLOCK_CAP:
                _hit("block_hull_collapse")
                out.append((k << width, ((ke + 1) << width) - 1))
                continue
            while k <= ke:
                off = k << width
                out.extend(fn(off, max(a - off, 0), min(b - off, step - 1)))
                k += 1
        return merge_iv_c(out)

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if wa == ZERO and wb == ZERO:
            return ONE_L if (table & 1) else ZERO_L
        if wa == ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
        if wb == ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa == wb:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa > wb:
            wa, wb = wb, wa
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO_L
        if table == 15:
            return ONE_L
        if table == 0b1100:
            return (wa, 0)
        if table == 0b0011:
            return (wa, 1)
        if table == 0b1010:
            return (wb, 0)
        if table == 0b0101:
            return (wb, 1)
        if allow_neg_out and (table & 1):
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)

    T = {D: ONE_L}
    bus_iv = {D: [(0, comb(m, D) - 1)]}
    r4b_msb_only = {}
    pending_shifts = {D: frozenset()}
    s = [(w, 0) for w in s_wires]
    member_lits = [ZERO_L] * m
    T_pre = [None] * m

    for p in range(m - 1, -1, -1):
        T_pre[p] = (T.get(2, ZERO_L), T.get(3, ZERO_L))
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = ({t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
                  if w_s > 0 else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T})

        if _trace_out is not None:
            _trace_out.append((p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                               dict(r4b_msb_only), dict(pending_shifts), w_s))

        incs, inc_unguarded, new_s_terms = {}, {}, []
        for t, Tt in T.items():
            if Tt == ZERO_L:
                continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero")
                incs[t] = Tt
                inc_unguarded[t] = False
                continue
            cap_t = comb(p + 1, t)
            if const >= cap_t:
                continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const

            only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t - 1, const))
            if only_msb_ge:
                _hit("rule3_only_msb_ge")
            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            for j in range(w_t):
                kb = (neg >> j) & 1
                carries.append((carry, kb))
                if only_msb_ge and j >= rem_w:
                    if j == w_t - 1:
                        carry = s[w_t - 1]
                    continue
                if not has_pend_t and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w:
                    hi_prefix = const & ~((1 << (j + 1)) - 1)
                    if (hi_prefix | (1 << j)) >= cap_t:
                        skipped_mask |= 1 << j
                        _hit("rule3_cap_prefix_skip")
                        continue
                _hit("carry_kb1" if kb else "carry_kb0")
                carry = lgate(0b1110, s[j], carry) if kb else lgate(0b1000, s[j], carry)

            can_omit = True
            mod_wt = 1 << w_t
            for t2, iv_raw in bus_iv.items():
                if t2 == t:
                    continue
                iv2 = mod_iv_c(iv_raw, mod_wt)
                if only_msb_ge:
                    if max((b_v for _, b_v in iv2), default=-1) < (1 << (w_t - 1)):
                        continue
                else:
                    if max((_max_masked_on_interval(a, b_v, skipped_mask) for a, b_v in iv2), default=-1) < const:
                        continue
                if t == 1 and t2 > 0:
                    const2 = comb(p, t2)
                    if const2 == 0 or (const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t):
                        _hit("rule5_t1_dom")
                        continue
                can_omit = False
                break
            _hit("rule5_unguarded" if can_omit else "rule5_guarded")
            inc = carry if can_omit else lgate(0b1000, Tt, carry)
            incs[t] = inc
            inc_unguarded[t] = can_omit
            if t == 1:
                _hit("rule1_skip_t1")
            else:
                _hit("rule2_trim_rem_w")
                new_s_terms.append((t, const, cap_t, inc, carries, w_t, rem_w))
        if not incs:
            continue
        inc_list = list(incs.values())
        inc_any = ZERO_L
        for idx_i, inc in enumerate(inc_list):
            inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=(idx_i < len(inc_list) - 1))
        member_lits[p] = inc_any

        r4_fold, r4b_applied = set(), {}
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            pend_cur = pending_shifts.get(t, frozenset())
            for j in range(min(w_t, rem_w)):
                if any(not ((j1 >= rem_w and j < j1) or (j1 == j and carries[j][1] == 1)) for j1 in pend_cur):
                    _hit("rule4b_pend_skip")
                    continue
                if carries[j][0] != ZERO_L and _check_multistep_r4b(p, t, j, const, cap_t):
                    r4_fold.add((t, j))
                    rc1 = comb(p - 1, t - 2)
                    rw1 = max(1, (rc1 - 1).bit_length()) if rc1 > 1 else 0
                    kb_j = carries[j][1]
                    _hit(f"rule4b_{'1step' if (t - 1 == 1 or rw1 <= j) else 'multistep'}_kb{kb_j}")
                    if j == rem_w - 1:
                        s_min = (const & ~((1 << j) - 1)) + (1 << j)
                        r4b_applied[t] = (j, s_min - const)

        newT, new_bus_iv, new_msb, new_pend = {}, {}, {}, {}
        if 0 in bus_iv or 1 in incs:
            iv0 = list(bus_iv.get(0, []))
            if 1 in incs and 1 in bus_iv:
                w_1 = max(1, (comb(p + 1, 1) - 1).bit_length()) if comb(p + 1, 1) > 1 else 0
                iv0.extend(split_blocks_c(
                    bus_iv[1], w_1,
                    lambda off, lo, hi, pv=p: [(off + pv, off + pv)] if lo <= pv <= hi else [],
                ))
            if iv0:
                new_bus_iv[0] = merge_iv_c(iv0)
                new_pend[0] = frozenset()

        for t in (set(T) | {t - 1 for t in incs}) - {0}:
            stay = T.get(t, ZERO_L)
            is_final_m0 = (p == 1 and t == 1)
            inc_above = incs.get(t + 1, ZERO_L)
            if t in incs:
                stay = lgate(0b0100, stay, incs[t],
                             allow_neg_out=not (is_final_m0 and inc_above == ZERO_L))
            newT[t] = lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

            if newT[t] != ZERO_L:
                iv_list, pend_t = [], set()
                has_true_stay = (t in bus_iv and comb(p, t) > 0)
                if has_true_stay:
                    const_s, cap_s = comb(p, t), comb(p + 1, t)
                    w_s_t = max(1, (cap_s - 1).bit_length()) if cap_s > 1 else 0
                    iv_list.extend(split_blocks_c(
                        bus_iv[t], w_s_t,
                        lambda off, lo, hi, cs=const_s: [(off + lo, off + min(hi, cs - 1))] if lo <= cs - 1 else [],
                    ))
                has_true_above = ((t + 1) in bus_iv and (t + 1) in incs)
                if has_true_above:
                    const_ab, cap_ab, rem_ab = comb(p, t + 1), comb(p + 1, t + 1), comb(p, t)
                    rem_w_ab = max(1, (rem_ab - 1).bit_length()) if rem_ab > 1 else 0
                    w_ab = max(1, (cap_ab - 1).bit_length()) if cap_ab > 1 else 0
                    shifts_in = {j for tt, j in r4_fold if tt == t + 1 and j < rem_w_ab}
                    shifts_in |= {j for j in pending_shifts.get(t + 1, ()) if j < rem_w_ab}
                    pend_t |= shifts_in
                    hi_cap = ((1 << w_ab) - 1) if pending_shifts.get(t + 1) else (cap_ab - 1)
                    step_r = 1 << rem_w_ab

                    def _shift_blk(off_r, rlo, rhi, cab=const_ab, sr=step_r, sh=shifts_in):
                        ylo, yhi = (rlo - cab) & (sr - 1), (rhi - cab) & (sr - 1)
                        if (rhi - rlo) >= sr or ylo > yhi:
                            return [(off_r, off_r + sr - 1)]
                        res_r = [(off_r + ylo, off_r + yhi)]
                        for sj in sh:
                            res_r.append((off_r + min(sr - 1, ylo + (1 << sj)),
                                          off_r + min(sr - 1, yhi + (1 << sj))))
                        return res_r

                    def _sub_top(off, lo, hi, cab=const_ab, hcap=hi_cap, rw=rem_w_ab, sfn=_shift_blk):
                        slo, shi = max(lo, cab), min(hi, hcap)
                        if slo > shi:
                            return []
                        return [(off + a_r, off + b_r) for a_r, b_r in split_blocks_c([(slo, shi)], rw, sfn)]

                    iv_list.extend(split_blocks_c(bus_iv[t + 1], w_ab, _sub_top))
                new_bus_iv[t] = merge_iv_c(iv_list)
                new_pend[t] = frozenset(pend_t)
                if has_true_above and not has_true_stay and (t + 1) in r4b_applied and not pending_shifts.get(t + 1):
                    new_msb[t] = r4b_applied[t + 1]

        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, r4b_msb_only, pending_shifts = new_bus_iv, new_msb, new_pend
        if not T or p == 0:
            continue
        next_cap = max(comb(p, t) for t in T)
        next_w = max(1, (next_cap - 1).bit_length()) if next_cap > 1 else 0
        s = s[:next_w]
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            ns = list(s)
            for j in range(min(next_w, w_t, rem_w)):
                cy, kb = carries[j]
                if (t, j) in r4_fold:
                    if kb == 0:
                        ns[j] = lgate(0b0110, ns[j], inc)
                    continue
                _hit("rule4_normal_kb1" if kb else "rule4_normal_kb0")
                flip = lgate(0b0100 if kb else 0b1000, inc, cy)
                ns[j] = lgate(0b0110, ns[j], flip)
            s = ns
    return member_lits, T_pre




# ----------------------------------------------------------------------------- signed-literal & decoder helpers (§4.2)
def _and_lit(c, a, b):
    """AND of two signed literals (wire, neg) -> signed literal (wire, 0), absorbing all negations."""
    wa, na = a
    wb, nb = b
    if wa < 0 or wb < 0:
        va = ((1 if wa == ONE else 0) ^ na) if wa < 0 else None
        vb = ((1 if wb == ONE else 0) ^ nb) if wb < 0 else None
        if va == 0 or vb == 0:
            return (ZERO, 0)
        if va == 1:
            return (wb, nb)
        if vb == 1:
            return (wa, na)
    tbl = 0
    for x in (0, 1):
        for y in (0, 1):
            if (x ^ na) & (y ^ nb):
                tbl |= 1 << (2 * x + y)
    return (c.gate(tbl, wa, wb), 0)


def _xor_lit(c, a, b):
    """XOR of two signed literals (wire, neg) -> signed literal (wire, 0), absorbing all negations."""
    wa, na = a
    wb, nb = b
    if wa < 0 or wb < 0:
        va = ((1 if wa == ONE else 0) ^ na) if wa < 0 else None
        vb = ((1 if wb == ONE else 0) ^ nb) if wb < 0 else None
        if va is not None and vb is not None:
            return (ONE if (va ^ vb) else ZERO, 0)
        if va is not None:
            return (wb, nb ^ va)
        return (wa, na ^ vb)
    tbl = 0
    for x in (0, 1):
        for y in (0, 1):
            if (x ^ na) ^ (y ^ nb):
                tbl |= 1 << (2 * x + y)
    return (c.gate(tbl, wa, wb), 0)


def build_onehot_pow2_lits(c, bits):
    """Balanced split-half 2^t-way one-hot decoder for t >= 1, returning signed literals (0 standalone NOTs)."""
    t = len(bits)
    assert t >= 1
    if t == 1:
        return [(bits[0], 1), (bits[0], 0)]
    kL = t // 2
    low = build_onehot_pow2_lits(c, bits[:kL])
    high = build_onehot_pow2_lits(c, bits[kL:])
    return [_and_lit(c, hi_l, lo_l) for hi_l in high for lo_l in low]


def build_gated_onehot_pow2_lits(c, bits, en_lit):
    """Recursive gated 2^t-way one-hot decoder: outputs [en & (x == j) for j in [2^t]], t >= 1, 0 standalone NOTs."""
    t = len(bits)
    assert t >= 1
    if t == 1:
        return [_and_lit(c, en_lit, (bits[0], 1)), _and_lit(c, en_lit, (bits[0], 0))]
    kL = t // 2
    low_g = build_gated_onehot_pow2_lits(c, bits[:kL], en_lit)
    high = build_onehot_pow2_lits(c, bits[kL:])
    return [_and_lit(c, hi_l, lo_l) for hi_l in high for lo_l in low_g]


def Dec_pow2(t):
    """Exact gate count of build_onehot_pow2_lits for integer t >= 1."""
    assert t >= 1
    if t == 1:
        return 0
    kL = t // 2
    return Dec_pow2(kL) + Dec_pow2(t - kL) + (1 << t)


def GDec(t):
    """Exact gate count of build_gated_onehot_pow2_lits for integer t >= 1."""
    assert t >= 1
    if t == 1:
        return 2
    kL = t // 2
    return GDec(kL) + Dec_pow2(t - kL) + (1 << t)


_U_CACHE = {}


def U_unrank(B):
    """Exact procedure-defined gate count U(B, 3) of build_unrank_state(B, 3) for integer B >= 6."""
    assert B >= 6
    if B not in _U_CACHE:
        H = comb(B, 3)
        rb = (H - 1).bit_length()
        c = Circuit()
        sw = [c.input() for _ in range(rb)]
        al, tp = build_unrank_state(c, sw, B, 3)
        assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
        act_roots = [w for w, _ in al if w >= 0]
        all_roots = list(dict.fromkeys(
            act_roots
            + [tp[p][0][0] for p in range(1, B - 2) if tp[p][0][0] >= 0]
            + [tp[p][1][0] for p in range(2, B - 1) if tp[p][1][0] >= 0]
        ))
        sz = c.size(all_roots)
        assert sz == c.size(act_roots)
        _U_CACHE[B] = sz
    return _U_CACHE[B]



# ----------------------------------------------------------------------------- Fermat-factor flex helpers & circuits
def _or_lit(c, a, b):
    """OR of two signed literals (wire, neg) -> signed literal (wire, 0), absorbing all negations."""
    wa, na = a
    wb, nb = b
    if wa < 0 or wb < 0:
        va = ((1 if wa == ONE else 0) ^ na) if wa < 0 else None
        vb = ((1 if wb == ONE else 0) ^ nb) if wb < 0 else None
        if va == 1 or vb == 1:
            return (ONE, 0)
        if va == 0:
            return (wb, nb)
        if vb == 0:
            return (wa, na)
    tbl = 0
    for x in (0, 1):
        for y in (0, 1):
            if (x ^ na) | (y ^ nb):
                tbl |= 1 << (2 * x + y)
    return (c.gate(tbl, wa, wb), 0)


def _is_fermat_factor(n):
    """Return True iff n >= 1 equals 2^s * d with d == 1 or d == 2^k + 1 (k >= 1)."""
    if n < 1:
        return False
    s = (n & -n).bit_length() - 1
    d = n >> s
    if d == 1:
        return True
    dm1 = d - 1
    return dm1 >= 2 and (dm1 & (dm1 - 1)) == 0


def chunk_partition(m, K):
    """Balanced K-chunk partition of m into r_hi = m mod K chunks of width g_hi = floor(m/K)+1
    followed by K - r_hi chunks of width g_lo = floor(m/K)."""
    assert K >= 1 and m >= 2 * K
    q, r = divmod(m, K)
    return [q + 1] * r + [q] * (K - r)


def QG_formula(m, K):
    return sum(1 << g for g in chunk_partition(m, K))


def GDec_gen_exact(m):
    """Exact reachable gate count of build_gated_onehot_gen(m) (accounting for Circuit memoization)."""
    if m == 1:
        return 0
    w_m = (m - 1).bit_length()
    c = Circuit()
    en = c.input()
    xb = [c.input() for _ in range(w_m)]
    outs = [w for w, _ in build_gated_onehot_gen(c, [(w, 0) for w in xb], (en, 0), m)]
    assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
    return c.size(outs)


def build_divmod_2kp1(c, x_lits, k_exp, max_x, _dm_branches=None):
    """Exact zero-ODC MSB-first restoring divmod(X, D) for D = 2^k_exp + 1 (k_exp >= 1),
    0 <= X <= max_x (proof.md §4.2a). Returns (q_lits_lsb, rem_lits_lsb), all positive wires."""
    assert k_exp >= 1 and max_x >= 0
    D = (1 << k_exp) + 1
    rem_lits = []
    hi_rem = 0
    q_lits_msb = []
    n = len(x_lits)

    def _hit(name):
        if _dm_branches is not None:
            _dm_branches[name] = _dm_branches.get(name, 0) + 1

    for j in range(n - 1, -1, -1):
        cand_lits = [x_lits[j]] + rem_lits
        hi_cand = min(2 * hi_rem + 1, max_x >> j)
        w_c = hi_cand.bit_length()
        cand_lits = cand_lits[:w_c]
        if hi_cand < D:
            _hit("dm_skip_lt_D")
            rem_lits = cand_lits
            hi_rem = hi_cand
            continue
        if hi_cand < (1 << (k_exp + 1)):
            _hit("dm_cmp_narrow")
            m_lo = (hi_cand - (1 << k_exp)).bit_length()
            cur = cand_lits[0]
            for b_i in range(1, m_lo):
                cur = _or_lit(c, cand_lits[b_i], cur)
            q_lit = _and_lit(c, cand_lits[k_exp], cur)
        else:
            _hit("dm_cmp_wide")
            m_lo = k_exp
            cur = cand_lits[0]
            for b_i in range(1, k_exp):
                cur = _or_lit(c, cand_lits[b_i], cur)
            q_lit = _or_lit(c, cand_lits[k_exp + 1], _and_lit(c, cand_lits[k_exp], cur))
        q_lits_msb.append(q_lit)

        if hi_cand == D:
            _hit("dm_sub_eq_D")
            new_rem = [_and_lit(c, cand_lits[0], (q_lit[0], q_lit[1] ^ 1))]
            for b_i in range(1, k_exp):
                new_rem.append(cand_lits[b_i])
            new_rem.append(_and_lit(c, cand_lits[k_exp], (q_lit[0], q_lit[1] ^ 1)))
            rem_lits = new_rem
            hi_rem = D - 1
            continue

        new_rem = [_xor_lit(c, cand_lits[0], q_lit)]
        if k_exp == 1:
            _hit("dm_sub_k1")
            new_rem.append(_xor_lit(c, cand_lits[1], _and_lit(c, cand_lits[0], q_lit)))
        else:
            need_bk = (j == 0) and (hi_cand >= (1 << (k_exp + 1)))
            max_b = k_exp if need_bk else (m_lo - 1 if hi_cand < (1 << (k_exp + 1)) else k_exp - 1)
            if need_bk:
                _hit("dm_sub_final_bk")
            elif hi_cand < (1 << (k_exp + 1)):
                _hit("dm_sub_narrow_borrow")
            else:
                _hit("dm_sub_mid_nobk")
            b_in = _and_lit(c, (cand_lits[0][0], cand_lits[0][1] ^ 1), q_lit) if max_b >= 1 else None
            for b_i in range(1, k_exp):
                ci = cand_lits[b_i]
                if b_i <= max_b:
                    new_rem.append(_xor_lit(c, ci, b_in))
                    if b_i + 1 <= max_b:
                        b_in = _and_lit(c, (ci[0], ci[1] ^ 1), b_in)
                else:
                    new_rem.append(ci)
            if need_bk:
                new_rem.append(_xor_lit(c, cand_lits[k_exp], _xor_lit(c, q_lit, b_in)))
            else:
                new_rem.append(_xor_lit(c, cand_lits[k_exp], q_lit))
        rem_lits = new_rem
        hi_rem = D - 1
    q_lits_lsb = list(reversed(q_lits_msb))
    assert all(neg == 0 for _, neg in q_lits_lsb) and all(neg == 0 for _, neg in rem_lits)
    return q_lits_lsb, rem_lits


def build_divmod_fermat(c, x_lits, D, max_x, _dm_branches=None):
    """Exact divmod(X, D) for Fermat-factor D = 2^s * d_odd (d_odd == 1 or 2^k + 1)."""
    assert _is_fermat_factor(D)
    if D == 1:
        return list(x_lits), []
    s = (D & -D).bit_length() - 1
    d_odd = D >> s
    lo = x_lits[:s]
    hi = x_lits[s:]
    if d_odd == 1:
        return hi, lo
    k_exp = (d_odd - 1).bit_length() - 1
    q_lits, r_hi = build_divmod_2kp1(c, hi, k_exp, max_x >> s, _dm_branches=_dm_branches)
    return q_lits, lo + r_hi


def build_gated_onehot_gen(c, bits_lits, en_lit, m):
    """Exact zero-ODC recursive gated one-hot decoder for c in [0, m) (m >= 1, proof.md §4.2c)."""
    if m == 1:
        return [en_lit]
    if m & (m - 1) == 0:
        t = m.bit_length() - 1
        assert all(neg == 0 for _, neg in bits_lits[:t])
        return build_gated_onehot_pow2_lits(c, [w for w, _ in bits_lits[:t]], en_lit)
    k = (m - 1).bit_length()
    half = 1 << (k - 1)
    msb = bits_lits[k - 1]
    en_lo = _and_lit(c, en_lit, (msb[0], msb[1] ^ 1))
    en_hi = _and_lit(c, en_lit, msb)
    return (
        build_gated_onehot_gen(c, bits_lits[:k - 1], en_lo, half)
        + build_gated_onehot_gen(c, bits_lits[:(m - half - 1).bit_length()], en_hi, m - half)
    )


def build_mux_tree_gen(c, wires, sel_w):
    """Exact binary MUX tree for N = len(wires) >= 1 inputs, sel in [0, N) (proof.md §4.4).
    Exact gate count: 3 * (N - 1) (0 standalone NOTs, 0 ODCs)."""
    n = len(wires)
    if n == 1:
        return wires[0]
    k = (n - 1).bit_length()
    half = 1 << (k - 1)
    lo = build_mux_tree_gen(c, wires[:half], sel_w[:k - 1])
    hi = build_mux_tree_gen(c, wires[half:], sel_w[:(n - half - 1).bit_length()])
    return c.XOR(lo, c.AND(sel_w[k - 1], c.XOR(lo, hi)))


def build_query_flex(B, m, b, _branch_counts=None, _dm_branches=None):
    """Full Query circuit for wy-kb3-tile-flex (B >= 8, Fermat-factor m >= 4, b >= 1).
    Index encoding: i = (((s * m + x3) * m + x2) * m + x1) * b + cw in [0, H * m^3 * b).
    Outputs: oh_w (B*m wires, state), q2_w (B*m wires, Server 2 query), cw_w (ceil(log2 b) wires, state)."""
    assert B >= 8 and m >= 4 and b >= 1 and _is_fermat_factor(m) and _is_fermat_factor(b)
    H = comb(B, 3)
    n0 = H * (m ** 3) * b
    w_idx = (n0 - 1).bit_length()
    bm = B * m
    w_m = (m - 1).bit_length()
    c = Circuit()
    idx_w = [c.input() for _ in range(w_idx)]
    coins = [c.input() for _ in range(bm)]
    cur = [(w, 0) for w in idx_w]
    max_cur = n0 - 1

    cur, cw_lits = build_divmod_fermat(c, cur, b, max_cur, _dm_branches=_dm_branches)
    max_cur //= b
    cur, x1_lits = build_divmod_fermat(c, cur, m, max_cur, _dm_branches=_dm_branches)
    max_cur //= m
    cur, x2_lits = build_divmod_fermat(c, cur, m, max_cur, _dm_branches=_dm_branches)
    max_cur //= m
    s_lits, x3_lits = build_divmod_fermat(c, cur, m, max_cur, _dm_branches=_dm_branches)
    max_cur //= m
    assert max_cur == H - 1 and len(s_lits) == (H - 1).bit_length()
    s_w = [w for w, _ in s_lits]
    x1_w = [w for w, _ in x1_lits]
    x2_w = [w for w, _ in x2_lits]
    x3_w = [w for w, _ in x3_lits]
    cw_w = [w for w, _ in cw_lits]

    active_lits, T_pre = build_unrank_state(c, s_w, B, 3, _branch_counts=_branch_counts)
    d12 = [c.XOR(x1_w[j], x2_w[j]) for j in range(w_m)]
    d13 = [c.XOR(x1_w[j], x3_w[j]) for j in range(w_m)]
    d23 = [c.XOR(x2_w[j], x3_w[j]) for j in range(w_m)]
    oh_w = []
    for p in range(B):
        t2_lit, t3_lit = T_pre[p]
        if p == 0:
            coord = x1_lits
        elif p == 1:
            coord = [_xor_lit(c, x1_lits[j], _and_lit(c, t2_lit, (d12[j], 0))) for j in range(w_m)]
        elif p <= B - 3:
            coord = [
                _xor_lit(c, _xor_lit(c, x1_lits[j], _and_lit(c, t2_lit, (d12[j], 0))), _and_lit(c, t3_lit, (d13[j], 0)))
                for j in range(w_m)
            ]
        elif p == B - 2:
            coord = [_xor_lit(c, x2_lits[j], _and_lit(c, t3_lit, (d23[j], 0))) for j in range(w_m)]
        else:
            coord = x3_lits
        lits = build_gated_onehot_gen(c, coord, active_lits[p], m)
        assert all(neg == 0 for _, neg in lits)
        oh_w.extend([w for w, _ in lits])
    q2_w = [c.XOR(cj, ej) for cj, ej in zip(coins, oh_w)]
    return c, idx_w, coins, oh_w, q2_w, cw_w


_GQ_FLEX_CACHE = {}


def GQ_flex_exact(B, m, b):
    key = (B, m, b)
    if key not in _GQ_FLEX_CACHE:
        c, idx_w, coins, oh_w, q2_w, cw_w = build_query_flex(B, m, b)
        assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
        _GQ_FLEX_CACHE[key] = c.size(oh_w + q2_w + cw_w)
    return _GQ_FLEX_CACHE[key]


def GA_flex_formula(B, m, b, K):
    return B * m * b * (comb(B - 1, 2) * (K * K) - 1)


def GP_flex_formula(B, m, b, K):
    Q_G = QG_formula(m, K)
    return 3 * comb(B, 3) * m * b * (Q_G - K - m) * (Q_G - K)


def GR_flex_formula(B, m, b):
    return 3 * B * m * b + 2 * b - 3


def subtable_layout_offsets(B, m, K):
    """Sorted-by-descending-size storage layout of all P_pairs * K^2 sub-tables (proof.md §1.2).
    Returns dict mapping (pair_idx, ca, cb) -> (base_block_offset, size_blocks) and verifies EVERY
    sub-table starts at an exact multiple of its own power-of-two size 2^{g_a + g_b}."""
    widths = chunk_partition(m, K)
    P_pairs = comb(B, 2)
    entries = []
    for ca in range(K):
        for cb in range(K):
            exp = widths[ca] + widths[cb]
            for pi in range(P_pairs):
                entries.append((-exp, pi, ca, cb, 1 << exp))
    entries.sort()
    offsets = {}
    cur = 0
    for _, pi, ca, cb, sz in entries:
        assert cur % sz == 0, f"misaligned subtable ({pi},{ca},{cb}): cur={cur} sz={sz}"
        offsets[(pi, ca, cb)] = (cur, sz)
        cur += sz
    Q_G = QG_formula(m, K)
    assert cur == P_pairs * Q_G * Q_G
    return offsets, cur


def build_preprocess_triple_flex(c, x_wires, m, K):
    """Shared-1D / disjoint-2D per-(triple, word_bit) preprocessing circuit for balanced K-chunk partition
    chunk_partition(m, K) (proof.md §4.1). Exact gate count: 3 * m * (Q_G - K - m) * (Q_G - K)."""
    widths = chunk_partition(m, K)
    starts = []
    acc = 0
    for gw in widths:
        starts.append(acc)
        acc += gw
    assert acc == m
    cm_all = [(ch, mk) for ch, gw in enumerate(widths) for mk in range(1, 1 << gw)]

    def x_at(i0, i1, i2):
        return x_wires[(i0 * m + i1) * m + i2]

    L0, L1, L2 = {}, {}, {}
    for ch, gw in enumerate(widths):
        st = starts[ch]
        w_ge2 = [mk for mk in range(1, 1 << gw) if mk.bit_count() >= 2]
        for i1 in range(m):
            for i2 in range(m):
                for off in range(gw):
                    L0[(ch, 1 << off, i1, i2)] = x_at(st + off, i1, i2)
                for mk in w_ge2:
                    lsb = mk & -mk
                    L0[(ch, mk, i1, i2)] = c.XOR(L0[(ch, mk ^ lsb, i1, i2)], L0[(ch, lsb, i1, i2)])
        for i0 in range(m):
            for i2 in range(m):
                for off in range(gw):
                    L1[(ch, 1 << off, i0, i2)] = x_at(i0, st + off, i2)
                for mk in w_ge2:
                    lsb = mk & -mk
                    L1[(ch, mk, i0, i2)] = c.XOR(L1[(ch, mk ^ lsb, i0, i2)], L1[(ch, lsb, i0, i2)])
        for i0 in range(m):
            for i1 in range(m):
                for off in range(gw):
                    L2[(ch, 1 << off, i0, i1)] = x_at(i0, i1, st + off)
                for mk in w_ge2:
                    lsb = mk & -mk
                    L2[(ch, mk, i0, i1)] = c.XOR(L2[(ch, mk ^ lsb, i0, i1)], L2[(ch, lsb, i0, i1)])

    T01, T02, T12 = {}, {}, {}
    for i2 in range(m):
        for ch0, mk0 in cm_all:
            for ch1, mk1 in cm_all:
                if mk0.bit_count() == 1:
                    T01[(ch0, mk0, ch1, mk1, i2)] = L1[(ch1, mk1, starts[ch0] + mk0.bit_length() - 1, i2)]
                elif mk1.bit_count() == 1:
                    T01[(ch0, mk0, ch1, mk1, i2)] = L0[(ch0, mk0, starts[ch1] + mk1.bit_length() - 1, i2)]
                else:
                    lsb1 = mk1 & -mk1
                    T01[(ch0, mk0, ch1, mk1, i2)] = c.XOR(
                        T01[(ch0, mk0, ch1, mk1 ^ lsb1, i2)], T01[(ch0, mk0, ch1, lsb1, i2)]
                    )
    for i1 in range(m):
        for ch0, mk0 in cm_all:
            for ch2, mk2 in cm_all:
                if mk0.bit_count() == 1:
                    T02[(ch0, mk0, ch2, mk2, i1)] = L2[(ch2, mk2, starts[ch0] + mk0.bit_length() - 1, i1)]
                elif mk2.bit_count() == 1:
                    T02[(ch0, mk0, ch2, mk2, i1)] = L0[(ch0, mk0, i1, starts[ch2] + mk2.bit_length() - 1)]
                else:
                    lsb2 = mk2 & -mk2
                    T02[(ch0, mk0, ch2, mk2, i1)] = c.XOR(
                        T02[(ch0, mk0, ch2, mk2 ^ lsb2, i1)], T02[(ch0, mk0, ch2, lsb2, i1)]
                    )
    for i0 in range(m):
        for ch1, mk1 in cm_all:
            for ch2, mk2 in cm_all:
                if mk1.bit_count() == 1:
                    T12[(ch1, mk1, ch2, mk2, i0)] = L2[(ch2, mk2, i0, starts[ch1] + mk1.bit_length() - 1)]
                elif mk2.bit_count() == 1:
                    T12[(ch1, mk1, ch2, mk2, i0)] = L1[(ch1, mk1, i0, starts[ch2] + mk2.bit_length() - 1)]
                else:
                    lsb2 = mk2 & -mk2
                    T12[(ch1, mk1, ch2, mk2, i0)] = c.XOR(
                        T12[(ch1, mk1, ch2, mk2 ^ lsb2, i0)], T12[(ch1, mk1, ch2, lsb2, i0)]
                    )
    return T01, T02, T12


def build_answer_flex(c, fetched_by_block, B, m, b, K):
    """Server Answer_j XOR accumulation circuit (proof.md §4.3): exact B*m*b*(C(B-1,2)*K^2 - 1) XOR gates."""
    n_terms = comb(B - 1, 2) * (K * K)
    D_out = []
    for p in range(B):
        for xp in range(m):
            for j in range(b):
                terms = fetched_by_block[(p, xp, j)]
                assert len(terms) == n_terms
                acc = terms[0]
                for w_t in terms[1:]:
                    acc = c.XOR(acc, w_t)
                D_out.append(acc)
    return D_out


def build_reconstruct_flex(c, oh_w, a1_w, a2_w, cw_w, b):
    """Client Reconstruct circuit (proof.md §4.4): b parallel word-bit accumulators + build_mux_tree_gen(b).
    Exact gate count: 3 * B * m * b + 2 * b - 3 (0 standalone NOTs)."""
    bm = len(oh_w)
    assert len(a1_w) == bm * b and len(a2_w) == bm * b
    word_bits = []
    for j in range(b):
        acc = c.AND(oh_w[0], c.XOR(a1_w[j], a2_w[j]))
        for q in range(1, bm):
            acc = c.XOR(acc, c.AND(oh_w[q], c.XOR(a1_w[q * b + j], a2_w[q * b + j])))
        word_bits.append(acc)
    return build_mux_tree_gen(c, word_bits, cw_w)


# ----------------------------------------------------------------------------- bit-sliced helpers & §5 kind-3 verifiers
def _slice(table, x, y, mask):
    out = 0
    if table & 1: out |= ~x & ~y
    if table & 2: out |= ~x & y
    if table & 4: out |= x & ~y
    if table & 8: out |= x & y
    return out & mask


def _eval_all_sliced(c, cols, n_vecs):
    mask = (1 << n_vecs) - 1
    val = {ZERO: 0, ONE: mask}
    val.update(cols)
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[i] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[i] = (~val[nd[1]]) & mask
    return val


def _eval_sliced(c, cols, outputs, n_vecs):
    val = _eval_all_sliced(c, cols, n_vecs)
    return [val[o] for o in outputs]


def _rep_bits(val, width, times):
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1:
            res = (res << cur_w) | cur
        n >>= 1
        if n:
            cur = (cur << cur_w) | cur
            cur_w <<= 1
    return res


def colex_subsets(m, k):
    return sorted(combinations(range(m), k), key=lambda S: tuple(reversed(S)))


def colex_triples(B):
    return sorted(combinations(range(B), 3), key=lambda tr: (tr[2], tr[1], tr[0]))


def check_unrank_invariant(m, k):
    cap = comb(m, k)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    member_lits, T_pre = build_unrank_state(c, s_wires, m, k, _trace_out=snaps)
    assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            raise AssertionError("standalone NOT in build_unrank_state")
    subs = colex_subsets(m, k)
    got_mem = [(val[w] ^ (mk if ng else 0)) for w, ng in member_lits]
    want_mem = [0] * m
    want_t2 = [0] * m
    want_t3 = [0] * m
    for rk, S in enumerate(subs):
        bit = 1 << rk
        b1, b2, b3 = S
        want_mem[b1] |= bit; want_mem[b2] |= bit; want_mem[b3] |= bit
        for p in range(m):
            rem_cnt = (1 if b1 <= p else 0) + (1 if b2 <= p else 0) + (1 if b3 <= p else 0)
            if rem_cnt == 2: want_t2[p] |= bit
            elif rem_cnt == 3: want_t3[p] |= bit
    assert got_mem == want_mem, ("FUNC-MEM", m, k)
    for p in range(m):
        (w2, n2), (w3, n3) = T_pre[p]
        assert (val[w2] ^ (mk if n2 else 0)) == want_t2[p], ("FUNC-T2", m, k, p)
        assert (val[w3] ^ (mk if n3 else 0)) == want_t3[p], ("FUNC-T3", m, k, p)
    cur_t = [k] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            for tf, col in t_cols.items():
                assert ((col >> rk) & 1) == (1 if ts == tf else 0), ("I1", m, k, rk, p, tf, ts)
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), ("I3", m, k, rk, p, ts, rs, s_bus)
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ())
                    assert rs >= comb(p, ts) and rs < diff
                if ts in msb_snap and msb_snap[ts] == (w_ts - 1, comb(p, ts)):
                    assert ((s_lo >> (w_ts - 1)) & 1) == (1 if rs >= comb(p, ts) else 0)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


UNRANK_SMALL_CASES = [(8, 3), (9, 3), (10, 3), (12, 3), (15, 3), (16, 3)]
PARAMS = [
    (102, 17, 12, 2),   # Headline: NEW #1 W*C = 2.4694e13 (-19.22%), NEW #1 W*L = 8.2421e13 (-12.58%)
    (152, 9, 24, 1),    # Secondary: K = 1 (g = 9), W = 747.8M, W*C = 2.5576e13, W*L = 8.5445e13
]


def branch_coverage_report(cases=UNRANK_SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = PARAMS
    per_exh, per_cases = {}, {}
    for B, k in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(B, k) - 1).bit_length()))]
        build_unrank_state(c, sw, B, k, _branch_counts=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((B, k), cnt))
    dm_exh = {}
    for k_exp, max_x in [(1, 3), (1, 11), (1, 29), (2, 5), (2, 6), (2, 17), (3, 9), (3, 10), (3, 35), (4, 17), (4, 18), (4, 100)]:
        c = Circuit()
        xw = [c.input() for _ in range(max_x.bit_length())]
        build_divmod_2kp1(c, [(w, 0) for w in xw], k_exp, max_x, _dm_branches=dm_exh)
    for name, cnt in dm_exh.items():
        per_exh[name] = per_exh.get(name, 0) + cnt
        per_cases.setdefault(name, []).append(("divmod_small", cnt))

    per_par = {}
    for B, m, b, K in target_params:
        bc, dmb = {}, {}
        build_query_flex(B, m, b, _branch_counts=bc, _dm_branches=dmb)
        for d in (bc, dmb):
            for name, cnt in d.items():
                per_par[name] = per_par.get(name, 0) + cnt
    missing = sorted(set(per_par) - set(per_exh))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    return [
        {
            "branch": name,
            "exhaustive_firings": per_exh.get(name, 0),
            "params_firings": per_par.get(name, 0),
            "exhaustive_cases": per_cases.get(name, []),
        }
        for name in sorted(set(per_exh) | set(per_par))
    ]


def _check_restricted_and_nonunrank_odc(c, outputs, idx_wires, n_vecs, u_max_id=-1, idx_vals=None):
    if idx_vals is None:
        mask = (1 << n_vecs) - 1
        cols = {}
        for bi, w in enumerate(idx_wires):
            half = 1 << bi
            blk = ((1 << half) - 1) << half
            step = half << 1
            reps = (n_vecs + step - 1) // step
            cols[w] = _rep_bits(blk, step, reps) & mask
    else:
        n_vecs = len(idx_vals)
        mask = (1 << n_vecs) - 1
        cols = {w: sum((1 << vi) for vi, iv in enumerate(idx_vals) if (iv >> bi) & 1) for bi, w in enumerate(idx_wires)}
    for w_in in c.inputs:
        if w_in not in cols:
            cols[w_in] = 0
    base = _eval_all_sliced(c, cols, n_vecs)
    n_nodes = len(c.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i)
                desc[u].update(desc[i])
        elif nd[0] == "not":
            raise AssertionError("standalone NOT gate found")
    # Restrict to live gates reachable from outputs
    live = set()
    stack = list(outputs)
    while stack:
        u = stack.pop()
        if u < 0 or u in live: continue
        live.add(u)
        nd = c.nodes[u]
        if nd[0] == "g":
            stack.append(nd[2]); stack.append(nd[3])
    gates = [i for i in sorted(live) if c.nodes[i][0] == "g"]
    checked = 0
    for g_id in gates:
        v2 = dict(base)
        v2[g_id] = (~base[g_id]) & mask
        for j in range(g_id + 1, n_nodes):
            nd = c.nodes[j]
            if nd[0] == "g":
                v2[j] = _slice(nd[1], v2[nd[2]], v2[nd[3]], mask)
        obs = 0
        for o in outputs:
            obs |= base[o] ^ v2[o]
        assert obs != 0, f"dead gate {g_id}"
        gv = base[g_id] & obs
        assert gv != 0 and gv != obs, f"const-replaceable gate {g_id}"
        _, _, a, b = c.nodes[g_id]
        for cand in (a, b):
            cv = base[cand] & obs
            assert cv != gv and ((~base[cand]) & obs) != gv, f"own-input-replaceable gate {g_id} by {cand}"
        if u_max_id >= 0 and g_id > u_max_id:
            for w in sorted(live):
                if w == g_id or w in desc[g_id]:
                    continue
                cv = base[w] & obs
                assert cv != gv and ((~base[w]) & obs) != gv, f"global-wire-replaceable gate {g_id} by {w}"
        checked += 1
    return checked


def verify_divmod_small():
    checked = 0
    for k_exp in (1, 2, 3, 4):
        D = (1 << k_exp) + 1
        for max_x in (D, D + 1, 2 * D, 3 * D + 2, 6 * D + 5):
            w_x = max_x.bit_length()
            c = Circuit()
            xw = [c.input() for _ in range(w_x)]
            ql, rl = build_divmod_2kp1(c, [(w, 0) for w in xw], k_exp, max_x)
            assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
            outs = [w for w, _ in (ql + rl)]
            n_vecs = max_x + 1
            cols = {xw[bi]: sum((1 << xv) for xv in range(n_vecs) if (xv >> bi) & 1) for bi in range(w_x)}
            got = _eval_sliced(c, cols, outs, n_vecs)
            nq = len(ql)
            for xv in range(n_vecs):
                qv = sum(((got[bi] >> xv) & 1) << bi for bi in range(nq))
                rv = sum(((got[nq + bi] >> xv) & 1) << bi for bi in range(len(rl)))
                assert (qv, rv) == divmod(xv, D)
            checked += _check_restricted_and_nonunrank_odc(c, outs, xw, n_vecs, u_max_id=-1) + n_vecs
    return checked


def verify_gdec_gen_kind3():
    checked = 0
    for m in (2, 3, 4, 5, 6, 8, 9, 12, 16, 17, 32, 33, 72):
        w_m = (m - 1).bit_length()
        c = Circuit()
        en = c.input()
        xb = [c.input() for _ in range(w_m)]
        outs = [w for w, _ in build_gated_onehot_gen(c, [(w, 0) for w in xb], (en, 0), m)]
        g_exact = GDec_gen_exact(m)
        assert c.size(outs) == g_exact and len(c.nodes) - (w_m + 1) == g_exact
        if m & (m - 1) == 0:
            assert g_exact == GDec(m.bit_length() - 1)
        elif ((m - 1) & (m - 2)) == 0:
            assert g_exact == 2 + GDec((m - 1).bit_length() - 1)
        assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
        vals = [(v << 1) | e for v in range(m) for e in (0, 1)]
        cols = {w: sum((1 << vi) for vi, iv in enumerate(vals) if (iv >> bi) & 1) for bi, w in enumerate([en] + xb)}
        got = _eval_sliced(c, cols, outs, len(vals))
        for j in range(m):
            want = 1 << (2 * j + 1)
            assert got[j] == want
        checked += _check_restricted_and_nonunrank_odc(c, outs, [en] + xb, len(vals), u_max_id=0, idx_vals=vals)
    return checked


def verify_preprocess_triple_flex_supports(m, K):
    Q_G = QG_formula(m, K)
    widths = chunk_partition(m, K)
    starts = []
    acc = 0
    for gw in widths:
        starts.append(acc); acc += gw
    c = Circuit()
    x_w = [c.input() for _ in range(m ** 3)]
    T01, T02, T12 = build_preprocess_triple_flex(c, x_w, m, K)
    exp_gp = 3 * m * (Q_G - K - m) * (Q_G - K)
    all_outs = list(T01.values()) + list(T02.values()) + list(T12.values())
    assert c.size(all_outs) == exp_gp and len(c.nodes) - len(x_w) == exp_gp
    assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
    sup = {x_w[idx]: (1 << idx) for idx in range(m ** 3)}
    seen = set(sup.values())
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            assert nd[1] == 0b0110
            sa, sb = sup[nd[2]], sup[nd[3]]
            assert (sa & sb) == 0
            so = sa ^ sb
            assert so not in seen
            seen.add(so)
            sup[i] = so
    for (ch0, mk0, ch1, mk1, i2), w_id in T01.items():
        want = 0
        for o0 in range(widths[ch0]):
            if (mk0 >> o0) & 1:
                for o1 in range(widths[ch1]):
                    if (mk1 >> o1) & 1:
                        want |= 1 << (((starts[ch0] + o0) * m + (starts[ch1] + o1)) * m + i2)
        assert sup[w_id] == want
    for (ch0, mk0, ch2, mk2, i1), w_id in T02.items():
        want = 0
        for o0 in range(widths[ch0]):
            if (mk0 >> o0) & 1:
                for o2 in range(widths[ch2]):
                    if (mk2 >> o2) & 1:
                        want |= 1 << (((starts[ch0] + o0) * m + i1) * m + (starts[ch2] + o2))
        assert sup[w_id] == want
    for (ch1, mk1, ch2, mk2, i0), w_id in T12.items():
        want = 0
        for o1 in range(widths[ch1]):
            if (mk1 >> o1) & 1:
                for o2 in range(widths[ch2]):
                    if (mk2 >> o2) & 1:
                        want |= 1 << ((i0 * m + (starts[ch1] + o1)) * m + (starts[ch2] + o2))
        assert sup[w_id] == want
    return len(seen)


def verify_e2e_flex_small():
    """End-to-end 2-server PIR verification on unequal-chunk non-power-of-two K_8^(3) (B=8, m=5, b=3, K=2 [3+2]):
      1. Exact sub-table descending-size power-of-two alignment (0 addressing gates);
      2. Exact Query_flex, Preprocess_flex, Answer_flex, Reconstruct_flex gate counts and zero NOTs;
      3. Exhaustive Query_flex ODC check on all 21,000 indices of (B=8, m=5, b=3);
      4. Full end-to-end PIR decryption using actual build_preprocess_triple_flex tables;
      5. Global §5 kind-3 non-descendant wire-replacement check on ALL 3*B*m*b + 2*b - 3 = 363 gates of Reconstruct."""
    B, m, b, K = 8, 5, 3, 2
    widths = chunk_partition(m, K)  # [3, 2]
    starts = [0, 3]
    assert widths == [3, 2]
    subtable_layout_offsets(B, m, K)
    triples = colex_triples(B)
    pairs = list(combinations(range(B), 2))

    c_ans = Circuit()
    n_terms = comb(B - 1, 2) * (K * K)
    fetched = {(p, xp, j): [c_ans.input() for _ in range(n_terms)] for p in range(B) for xp in range(m) for j in range(b)}
    D_out = build_answer_flex(c_ans, fetched, B, m, b, K)
    assert c_ans.size(D_out) == GA_flex_formula(B, m, b, K)
    assert sum(1 for nd in c_ans.nodes if nd[0] == "not") == 0

    c_rec = Circuit()
    oh_r = [c_rec.input() for _ in range(B * m)]
    a1_r = [c_rec.input() for _ in range(B * m * b)]
    a2_r = [c_rec.input() for _ in range(B * m * b)]
    cw_r = [c_rec.input() for _ in range((b - 1).bit_length())]
    out_r = build_reconstruct_flex(c_rec, oh_r, a1_r, a2_r, cw_r, b)
    assert c_rec.size([out_r]) == GR_flex_formula(B, m, b)
    assert sum(1 for nd in c_rec.nodes if nd[0] == "not") == 0

    cq, idx_w, coins, oh_w, q2_w, cw_w = build_query_flex(B, m, b)
    assert sum(1 for nd in cq.nodes if nd[0] == "not") == 0
    n0 = comb(B, 3) * (m ** 3) * b
    assert n0 == 21000
    # Exhaustive §8.5 functional reference check of composite Query_flex(B=8, m=5, b=3) on ALL 21,000 indices!
    mask_all = (1 << n0) - 1
    idx_cols = {}
    for bi, w_i in enumerate(idx_w):
        half = 1 << bi
        blk = ((1 << half) - 1) << half
        step = half << 1
        idx_cols[w_i] = _rep_bits(blk, step, (n0 + step - 1) // step) & mask_all
    want_oh = [0] * (B * m)
    want_cw = [0] * len(cw_w)
    for iv in range(n0):
        bit = 1 << iv
        q_tmp, zv = divmod(iv, b)
        q_tmp, x1v = divmod(q_tmp, m)
        q_tmp, x2v = divmod(q_tmp, m)
        sv, x3v = divmod(q_tmp, m)
        b1, b2, b3 = triples[sv]
        want_oh[b1 * m + x1v] |= bit
        want_oh[b2 * m + x2v] |= bit
        want_oh[b3 * m + x3v] |= bit
        for kb in range(len(cw_w)):
            if (zv >> kb) & 1:
                want_cw[kb] |= bit
    for coin_pat in (0, 1):
        cols_q = dict(idx_cols)
        for ci_idx, w_c in enumerate(coins):
            cols_q[w_c] = mask_all if ((ci_idx + coin_pat) & 1) else 0
        got_q = _eval_sliced(cq, cols_q, oh_w + q2_w + cw_w, n0)
        got_oh = got_q[:B * m]
        got_q2 = got_q[B * m:2 * B * m]
        got_cw = got_q[2 * B * m:]
        assert got_oh == want_oh, "EXHAUSTIVE Query_flex oh mismatch"
        assert got_cw == want_cw, "EXHAUSTIVE Query_flex cw mismatch"
        for ci_idx in range(B * m):
            exp_q2 = (want_oh[ci_idx] ^ mask_all) if ((ci_idx + coin_pat) & 1) else want_oh[ci_idx]
            assert got_q2[ci_idx] == exp_q2, f"EXHAUSTIVE Query_flex q2 mismatch at {ci_idx}"
    checked = 2 * n0 + _check_restricted_and_nonunrank_odc(cq, oh_w + cw_w, idx_w, n0, u_max_id=-1)
    # Also exhaustive §8.5 functional reference check on composite Query_flex(B=8, m=6, b=3) (all 36,288 indices, s_m = 1)!
    B2, m2, b2 = 8, 6, 3
    cq2, idx2, coins2, oh2, q2_2, cw2 = build_query_flex(B2, m2, b2)
    assert sum(1 for nd in cq2.nodes if nd[0] == "not") == 0
    n02 = comb(B2, 3) * (m2 ** 3) * b2
    assert n02 == 36288
    mk2 = (1 << n02) - 1
    cols2 = {}
    for bi, w_i in enumerate(idx2):
        half = 1 << bi
        blk = ((1 << half) - 1) << half
        step = half << 1
        cols2[w_i] = _rep_bits(blk, step, (n02 + step - 1) // step) & mk2
    for ci_idx, w_c in enumerate(coins2):
        cols2[w_c] = mk2 if (ci_idx & 1) else 0
    got2 = _eval_sliced(cq2, cols2, oh2 + q2_2 + cw2, n02)
    want_oh2 = [0] * (B2 * m2)
    want_cw2 = [0] * len(cw2)
    for iv in range(n02):
        bit = 1 << iv
        q_tmp, zv = divmod(iv, b2)
        q_tmp, x1v = divmod(q_tmp, m2)
        q_tmp, x2v = divmod(q_tmp, m2)
        sv, x3v = divmod(q_tmp, m2)
        b1, b2_i, b3 = triples[sv]
        want_oh2[b1 * m2 + x1v] |= bit
        want_oh2[b2_i * m2 + x2v] |= bit
        want_oh2[b3 * m2 + x3v] |= bit
        for kb in range(len(cw2)):
            if (zv >> kb) & 1:
                want_cw2[kb] |= bit
    assert got2[:B2 * m2] == want_oh2 and got2[2 * B2 * m2:] == want_cw2
    for ci_idx in range(B2 * m2):
        assert got2[B2 * m2 + ci_idx] == (want_oh2[ci_idx] ^ (mk2 if (ci_idx & 1) else 0))
    checked += n02

    cp = Circuit()
    xp_in = [cp.input() for _ in range(m ** 3)]
    T01_c, T02_c, T12_c = build_preprocess_triple_flex(cp, xp_in, m, K)
    keys01 = list(T01_c.keys()); outs01 = [T01_c[k] for k in keys01]
    keys02 = list(T02_c.keys()); outs02 = [T02_c[k] for k in keys02]
    keys12 = list(T12_c.keys()); outs12 = [T12_c[k] for k in keys12]

    db = {}
    for tr_idx, tr in enumerate(triples):
        for i0 in range(m):
            for i1 in range(m):
                for i2 in range(m):
                    for j in range(b):
                        db[(tr, i0, i1, i2, j)] = ((tr_idx * 17 + i0 * 7 + i1 * 11 + i2 * 13 + j * 5) >> 1) & 1

    pair_tbl = {(pa, pb): {} for pa, pb in pairs}
    for tr in triples:
        a, bb, cc = tr
        for j in range(b):
            vec = [db[(tr, i0, i1, i2, j)] for i0 in range(m) for i1 in range(m) for i2 in range(m)]
            r01 = cp.evaluate(vec, outs01)
            r02 = cp.evaluate(vec, outs02)
            r12 = cp.evaluate(vec, outs12)
            for (ch0, mk0, ch1, mk1, i2), v in zip(keys01, r01):
                pair_tbl[(a, bb)][(ch0, mk0, ch1, mk1, cc, i2, j)] = v
            for (ch0, mk0, ch2, mk2, i1), v in zip(keys02, r02):
                pair_tbl[(a, cc)][(ch0, mk0, ch2, mk2, bb, i1, j)] = v
            for (ch1, mk1, ch2, mk2, i0), v in zip(keys12, r12):
                pair_tbl[(bb, cc)][(ch1, mk1, ch2, mk2, a, i0, j)] = v

    def eval_tiled_answer(u_vec):
        cm = [[sum(u_vec[p * m + starts[ch] + o] << o for o in range(widths[ch])) for ch in range(K)] for p in range(B)]
        ans = [0] * (B * m * b)
        for pa, pb in pairs:
            tbl = pair_tbl[(pa, pb)]
            for ca in range(K):
                mka = cm[pa][ca]
                if mka == 0: continue
                for cb in range(K):
                    mkb = cm[pb][cb]
                    if mkb == 0: continue
                    for pc in range(B):
                        if pc == pa or pc == pb: continue
                        for ic in range(m):
                            for j in range(b):
                                ans[(pc * m + ic) * b + j] ^= tbl[(ca, mka, cb, mkb, pc, ic, j)]
        return ans

    for tr_idx in (0, 7, 27, 55):
        tr = triples[tr_idx]
        for i0, i1, i2 in ((0, 0, 0), (1, 3, 4), (4, 2, 1)):
            for j in range(b):
                iv = (((tr_idx * m + i2) * m + i1) * m + i0) * b + j
                i_bits = [(iv >> k) & 1 for k in range(len(idx_w))]
                u1 = [((tr_idx + q + j) & 1) for q in range(B * m)]
                q_res = cq.evaluate(i_bits + u1, oh_w + q2_w + cw_w)
                oh = q_res[:B * m]
                u2 = q_res[B * m:2 * B * m]
                cw_bits = q_res[2 * B * m:]
                assert sum(cw_bits[k] << k for k in range(len(cw_bits))) == j
                a1 = eval_tiled_answer(u1)
                a2 = eval_tiled_answer(u2)
                got = c_rec.evaluate(oh + a1 + a2 + cw_bits, [out_r])[0]
                assert got == db[(tr, i0, i1, i2, j)]
                checked += 1

    # Global §5 kind-3 non-descendant existing-wire replacement on ALL 363 gates of Reconstruct(B=8, m=5, b=3)!
    def eval_ans_sparse(x_ones, u_vec):
        ans = [0] * (B * m * b)
        for tr, i0, i1, i2, j in x_ones:
            a, bb, cc = tr
            u0, u1, u2 = u_vec[a * m + i0], u_vec[bb * m + i1], u_vec[cc * m + i2]
            if u1 and u2: ans[(a * m + i0) * b + j] ^= 1
            if u0 and u2: ans[(bb * m + i1) * b + j] ^= 1
            if u0 and u1: ans[(cc * m + i2) * b + j] ^= 1
        return ans

    traces = []
    seen_tr = set()
    bm = B * m

    def add_exec(tr_q, offs, u_ones, x_ones, cw):
        oh = [0] * bm
        for k_i in range(3):
            oh[tr_q[k_i] * m + offs[k_i]] = 1
        u1 = [0] * bm
        for pos in u_ones: u1[pos] = 1
        u2 = [u1[k_i] ^ oh[k_i] for k_i in range(bm)]
        a1 = eval_ans_sparse(x_ones, u1)
        a2 = eval_ans_sparse(x_ones, u2)
        cwb = [(cw >> k_i) & 1 for k_i in range(len(cw_r))]
        vec = oh + a1 + a2 + cwb
        key = tuple(vec)
        if key not in seen_tr:
            seen_tr.add(key)
            traces.append(vec)

    for cw in range(b):
        for tr in ((0, 1, 2), (0, 2, 3), (1, 2, 3), (0, 1, B - 1), (B - 3, B - 2, B - 1)):
            add_exec(tr, (0, 0, 0), (), (), cw)
        for q in range(bm):
            p = q // m; xp = q % m
            if p <= B - 3:
                tr1 = (p, B - 2, B - 1); o1 = (xp, 0, 0)
                ab = [bb for bb in range(B) if bb not in tr1]
                tr2 = tuple(sorted((p, ab[0], ab[1]))); o2 = tuple(xp if bb == p else 0 for bb in tr2)
            else:
                tr1 = (0, 1, p); o1 = (0, 0, xp)
                tr2 = (2, 3, p); o2 = (0, 0, xp)
            for tr, offs in ((tr1, o1), (tr2, o2)):
                Q_pos = [tr[k_i] * m + offs[k_i] for k_i in range(3)]
                add_exec(tr, offs, (), [(tr, *offs, cw)], cw)
                add_exec(tr, offs, Q_pos, [(tr, *offs, cw)], cw)
                add_exec(tr, offs, (), [(tr, *offs, j_all) for j_all in range(b)], cw)
                add_exec(tr, offs, (), (), cw)
                so = tuple(((o + 1) % m) if tr[k_i] == p else o for k_i, o in enumerate(offs))
                Q_s = [tr[k_i] * m + so[k_i] for k_i in range(3)]
                add_exec(tr, so, (), [(tr, *offs, cw)], cw)
                add_exec(tr, so, Q_s, [(tr, *offs, cw)], cw)
                if p >= B - 2:
                    ob = next(bb for bb in range(B) if bb not in tr)
                    tr_c = tuple(sorted((tr[0], tr[1], ob)))
                    add_exec(tr, offs, (ob * m,), [(tr_c, 0, 0, 0, cw)], cw)
        add_exec((0, 1, 2), (1, 0, 0), (), [((0, 1, 2), 1, 0, 0, cw)], cw)
        add_exec((0, 2, 3), (0, 0, 0), (), [((0, 2, 3), 0, 0, 0, cw)], cw)
        add_exec((0, 2, 3), (0, 0, 0), (0, 2 * m, 3 * m), [((0, 2, 3), 0, 0, 0, cw)], cw)
        add_exec((1, 2, 3), (0, 0, 0), (), [((1, 2, 3), 0, 0, 0, cw)], cw)

    n_vec = len(traces)
    mask = (1 << n_vec) - 1
    n_in = len(oh_r) + len(a1_r) + len(a2_r) + len(cw_r)
    cols = {bi: sum((1 << vi) for vi, tv in enumerate(traces) if tv[bi]) for bi in range(n_in)}
    base = _eval_all_sliced(c_rec, cols, n_vec)
    n_nodes = len(c_rec.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c_rec.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i); desc[u].update(desc[i])
    gates = [i for i, nd in enumerate(c_rec.nodes) if nd[0] == "g"]
    assert len(gates) == GR_flex_formula(B, m, b)
    for g_id in gates:
        cone = sorted(desc[g_id])
        v2 = {g_id: (~base[g_id]) & mask}
        for j in cone:
            nd = c_rec.nodes[j]
            v2[j] = _slice(nd[1], v2.get(nd[2], base[nd[2]]), v2.get(nd[3], base[nd[3]]), mask)
        obs = (base[out_r] ^ v2[out_r]) if out_r in v2 else 0
        assert obs != 0, f"Reconstruct dead gate {g_id}"
        gv = base[g_id] & obs
        assert gv != 0 and gv != obs, f"Reconstruct const gate {g_id}"
        for w in range(n_nodes):
            if w == g_id or w in desc[g_id]: continue
            cv = base[w] & obs
            assert cv != gv and ((~base[w]) & obs) != gv, f"Reconstruct gate {g_id} repl by {w}"
    return checked + n_vec * len(gates)


def small_case_test():
    checked = 0
    for B, k in UNRANK_SMALL_CASES:
        checked += check_unrank_invariant(B, k)
    checked += check_unrank_invariant(32, 3)
    checked += verify_divmod_small()
    checked += verify_gdec_gen_kind3()
    checked += verify_preprocess_triple_flex_supports(5, 2)
    checked += verify_preprocess_triple_flex_supports(6, 2)
    checked += verify_e2e_flex_small()
    for B, m, b, K in PARAMS:
        subtable_layout_offsets(B, m, K)
        c, idx_w, coins, oh_w, q2_w, cw_w = build_query_flex(B, m, b)
        assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
        gq = c.size(oh_w + q2_w + cw_w)
        assert gq == GQ_flex_exact(B, m, b)
        H = comb(B, 3)
        n0 = H * (m ** 3) * b
        for t_i in range(64):
            iv = (t_i * 158167891 + 17) % n0
            q_tmp, zv = divmod(iv, b)
            q_tmp, x1v = divmod(q_tmp, m)
            q_tmp, x2v = divmod(q_tmp, m)
            sv, x3v = divmod(q_tmp, m)
            rem = sv; chosen = []; k_rem = 3
            for p in range(B - 1, -1, -1):
                if k_rem == 0: break
                cp_k = comb(p, k_rem)
                if rem >= cp_k:
                    rem -= cp_k; chosen.append(p); k_rem -= 1
            b1, b2, b3 = sorted(chosen)
            i_bits = [(iv >> k_b) & 1 for k_b in range(len(idx_w))]
            u1 = [((t_i + q) & 1) for q in range(B * m)]
            res = c.evaluate(i_bits + u1, oh_w + q2_w + cw_w)
            oh = res[:B * m]; u2 = res[B * m:2 * B * m]; cwb = res[2 * B * m:]
            want_oh = [0] * (B * m)
            want_oh[b1 * m + x1v] = 1
            want_oh[b2 * m + x2v] = 1
            want_oh[b3 * m + x3v] = 1
            assert oh == want_oh
            assert u2 == [u1[q] ^ want_oh[q] for q in range(B * m)]
            assert sum(cwb[k_b] << k_b for k_b in range(len(cwb))) == zv
            checked += 1
    return checked


def point(B, m, b, K, w=W):
    assert B >= 8 and m >= 4 and b >= 1 and K >= 1
    assert _is_fermat_factor(m) and _is_fermat_factor(b)
    widths = chunk_partition(m, K)
    assert min(widths) >= 2
    Q_G = QG_formula(m, K)
    H = comb(B, 3)
    P_pairs = comb(B, 2)
    n0 = H * (m ** 3) * b
    eb = (B - 2) * m * b
    assert w // 2 < eb <= w, f"eb={eb} must satisfy w/2 < eb <= w"
    S = (P_pairs * (Q_G ** 2) - 1) * w + eb
    R = P_pairs * (K ** 2)
    U = P_pairs * (K ** 2) * eb
    server = dict(
        S=S, R=R, B=R, U=U,
        GA=GA_flex_formula(B, m, b, K),
        GP=GP_flex_formula(B, m, b, K),
        Cq=B * m,
        Ca=B * m * b,
    )
    return dict(
        id=f"k{B}_m{m}_b{b}_K{K}",
        family="wy-tiled-block-3",
        variant="wy-kb3-tile-flex",
        params=dict(B=B, m=m, b=b, K=K),
        source_stated=True,
        n0=n0,
        servers=[dict(server), dict(server)],
        GQ=GQ_flex_exact(B, m, b),
        GR=GR_flex_formula(B, m, b),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(B, m, b, K, w) for B, m, b, K in PARAMS]


def nominations():
    return []


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            Wv = W * s["R"] + s["GA"]
            C = s["Cq"] + s["Ca"]
            L = p["GQ"] + p["GR"]
            print(p["id"], "n0=%d" % p["n0"], "W=%d" % Wv, "S=%d" % s["S"],
                  "C=%d" % C, "L=%d" % L, "W*C=%.4e" % (Wv * C), "W*L=%.4e" % (Wv * L),
                  "P=%d" % (s["S"] + s["GP"]))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        rows = branch_coverage_report()
        print(_json.dumps({
            "mode": "small_case_test",
            "passed": True,
            "checked": checked,
            "branches_covered": all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0),
            "branch_coverage": rows,
        }))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": p["id"],
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p",
                "kp": "p",
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
