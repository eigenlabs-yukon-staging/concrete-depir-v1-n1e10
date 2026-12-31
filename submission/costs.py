"""Cost script: 2D-Tiled Complete K_B^(3) Woodruff-Yekhanin 2-server PIR (wy-kb3-tile, rules.md rev 6.4).

Standard library only, exact integers, deterministic. Combines complete K_B^(3) unrank-state Query
(build_unrank_state(B, 3) + recursive GDec(t)) with shared-1D / disjoint-2D bilinear chunk tiling
across all C(B, 2) pair tables.

Parameters: integers B >= 6, t >= 2 (m = 2^t), s >= 0 (b = 2^s), uniform chunk width g >= 1 dividing m
(K = m // g, Q_G = K * 2^g, H = C(B, 3), P_pairs = C(B, 2), eb = (B - 2) * m * b, r_blk = ceil(eb / w)).
    n_0 = H * m^3 * b
    per server (both identical):
      S = P_pairs * Q_G^2 * r_blk * w,
      R = B_blk = P_pairs * K^2 * r_blk,
      U = P_pairs * K^2 * eb,
      GA = B * m * b * (C(B - 1, 2) * K^2 - 1),
      GP = 3 * H * m * b * (Q_G - K - m) * (Q_G - K),
      Cq = B * m,
      Ca = B * m * b
    client:
      GQ = U(B, 3) + (4 * B - 9) * t + B * GDec(t) + B * m
      GR = 3 * B * m * b + 2 * b - 3
    errors: perfect correctness (kc = p), perfect one-server privacy (kp = p).

Headline point at n = 10^10 bits: k32_t6s3_g8 (B = 32, m = 64, b = 8, g = 8, K = 8, pad),
achieving W = 1,527,758,848, S = 68.17T, C = 18,432, L = 55,888, P = 98.88T,
W*C = 2.816e13 (-32.8% vs wy-tile-3d) and W*L = 8.538e13 (-31.6% vs wy-tile-3d).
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
    r5b_fired = False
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
                               dict(r4b_msb_only), dict(pending_shifts), r5b_fired, w_s))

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
            skip_or_above = False
            if t in incs:
                if t == 1 and 0 not in bus_iv and p <= 4:
                    stay = (incs[1][0], 1 - incs[1][1])
                    r5b_fired = True
                    _hit("rule5b_stay1")
                    if not inc_unguarded.get(1, False):
                        skip_or_above = True
                        _hit("rule5b_skip_or_above")
                else:
                    if is_final_m0 and r5b_fired:
                        skip_or_above = True
                        _hit("rule5b_final_p1")
                    stay = lgate(0b0100, stay, incs[t],
                                 allow_neg_out=not (is_final_m0 and (inc_above == ZERO_L or skip_or_above)))
            newT[t] = stay if skip_or_above else lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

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


def build_query(B, t, _branch_counts=None):
    """Query circuit of proof.md §4.2 for K_B^(3) (B >= 6, t >= 1, L_blk = 2^t, m = B*2^t, n_0 = C(B,3)*2^(3t)).

    Inputs:
      idx_w:  3*t + ceil(log2 C(B,3)) wires holding i = x1 + 2^t*(x2 + 2^t*(x3 + 2^t*s)), LSB first
      coins:  m = B * 2^t uniform coins u
    Outputs:
      oh_w:   m wires holding indicator 1_T (weight 3) of target triple (kept as client state)
      q2_w:   m wires holding q_2 = coins XOR oh_w (sent to server 2; q_1 = coins is free wiring)
    """
    assert B >= 6 and t >= 1
    Lblk = 1 << t
    m = B * Lblk
    H = comb(B, 3)
    rb = (H - 1).bit_length()
    c = Circuit()
    x1_w = [c.input() for _ in range(t)]
    x2_w = [c.input() for _ in range(t)]
    x3_w = [c.input() for _ in range(t)]
    s_w = [c.input() for _ in range(rb)]
    coins = [c.input() for _ in range(m)]
    active_lits, T_pre = build_unrank_state(c, s_w, B, 3, _branch_counts=_branch_counts)
    d12 = [c.XOR(x1_w[j], x2_w[j]) for j in range(t)]
    d13 = [c.XOR(x1_w[j], x3_w[j]) for j in range(t)]
    d23 = [c.XOR(x2_w[j], x3_w[j]) for j in range(t)]
    oh_w = []
    for p in range(B):
        t2_lit, t3_lit = T_pre[p]
        if p == 0:
            coord = x1_w
        elif p == 1:
            coord = [_xor_lit(c, (x1_w[j], 0), _and_lit(c, t2_lit, (d12[j], 0)))[0] for j in range(t)]
        elif p <= B - 3:
            coord = [
                _xor_lit(
                    c,
                    _xor_lit(c, (x1_w[j], 0), _and_lit(c, t2_lit, (d12[j], 0))),
                    _and_lit(c, t3_lit, (d13[j], 0)),
                )[0]
                for j in range(t)
            ]
        elif p == B - 2:
            coord = [_xor_lit(c, (x2_w[j], 0), _and_lit(c, t3_lit, (d23[j], 0)))[0] for j in range(t)]
        else:
            coord = x3_w
        lits = build_gated_onehot_pow2_lits(c, coord, active_lits[p])
        assert all(neg == 0 for _, neg in lits)
        oh_w.extend([w for w, _ in lits])
    q2_w = [c.XOR(cj, ej) for cj, ej in zip(coins, oh_w)]
    return c, x1_w + x2_w + x3_w + s_w, coins, oh_w, q2_w


def GQ_formula(B, t):
    """Exact gate count GQ for K_B^(3) (B >= 6, t >= 1, proof.md §0, §4.2)."""
    return U_unrank(B) + (4 * B - 9) * t + B * GDec(t) + B * (1 << t)



def GA_formula(B, t, s, g):
    m = 1 << t; b = 1 << s; K = m // g
    assert K * g == m
    return B * m * b * (comb(B - 1, 2) * (K * K) - 1)


def GP_formula(B, t, s, g):
    m = 1 << t; b = 1 << s; K = m // g
    assert K * g == m
    Q_G = K * (1 << g)
    return 3 * comb(B, 3) * m * b * (Q_G - K - m) * (Q_G - K)


def GR_formula(B, t, s):
    m = 1 << t; b = 1 << s
    return 3 * B * m * b + 2 * b - 3


def build_preprocess_triple(c, x_wires, m, g):
    """Shared-1D / disjoint-2D per-(triple, word_bit) preprocessing circuit (proof.md §4.1).

    x_wires: m^3 wires indexed x[i0][i1][i2] -> x_wires[(i0 * m + i1) * m + i2].
    Uniform chunk width g dividing m (K = m // g, Q_G = K * 2^g).
    Computes all three pair tables (axes (0,1)->2, (0,2)->1, (1,2)->0) with exact gate count
    3 * m * (Q_G - K - m) * (Q_G - K) and strictly unique non-empty Cartesian-product supports.
    Returns (T01, T02, T12) indexed by ((c_u, mask_u), (c_v, mask_v), i_other).
    """
    K = m // g
    assert K * g == m and g >= 2
    # Non-empty masks of width g grouped by weight (1..g), with lowest set bit decomposition
    nonempty = list(range(1, 1 << g))
    w_ge2 = [mk for mk in nonempty if mk.bit_count() >= 2]
    # Enumerate chunk-mask indices: (chunk_idx, mask)
    cm_all = [(ch, mk) for ch in range(K) for mk in nonempty]
    cm_ge2 = [(ch, mk) for ch in range(K) for mk in w_ge2]

    def x_at(i0, i1, i2):
        return x_wires[(i0 * m + i1) * m + i2]

    # Stage 1: shared 1D line sums along each axis (3 * m^2 * (Q_G - K - m) gates)
    # L0[(ch0, mk0), i1, i2] = XOR_{off in mk0} x[ch0*g + off, i1, i2]
    L0 = {}
    for ch in range(K):
        for i1 in range(m):
            for i2 in range(m):
                for off in range(g):
                    L0[(ch, 1 << off, i1, i2)] = x_at(ch * g + off, i1, i2)
                for mk in w_ge2:
                    lsb = mk & -mk
                    L0[(ch, mk, i1, i2)] = c.XOR(L0[(ch, mk ^ lsb, i1, i2)], L0[(ch, lsb, i1, i2)])
    L1 = {}
    for ch in range(K):
        for i0 in range(m):
            for i2 in range(m):
                for off in range(g):
                    L1[(ch, 1 << off, i0, i2)] = x_at(i0, ch * g + off, i2)
                for mk in w_ge2:
                    lsb = mk & -mk
                    L1[(ch, mk, i0, i2)] = c.XOR(L1[(ch, mk ^ lsb, i0, i2)], L1[(ch, lsb, i0, i2)])
    L2 = {}
    for ch in range(K):
        for i0 in range(m):
            for i1 in range(m):
                for off in range(g):
                    L2[(ch, 1 << off, i0, i1)] = x_at(i0, i1, ch * g + off)
                for mk in w_ge2:
                    lsb = mk & -mk
                    L2[(ch, mk, i0, i1)] = c.XOR(L2[(ch, mk ^ lsb, i0, i1)], L2[(ch, lsb, i0, i1)])

    # Stage 2: disjoint 2D plane sums for |mk_u| >= 2 AND |mk_v| >= 2 (3 * m * (Q_G - K - m)^2 gates)
    # Reuses Stage 1 directly whenever |mk_u| == 1 or |mk_v| == 1!
    T01 = {}
    for i2 in range(m):
        for ch0, mk0 in cm_all:
            for ch1, mk1 in cm_all:
                if mk0.bit_count() == 1:
                    off0 = mk0.bit_length() - 1
                    T01[(ch0, mk0, ch1, mk1, i2)] = L1[(ch1, mk1, ch0 * g + off0, i2)]
                elif mk1.bit_count() == 1:
                    off1 = mk1.bit_length() - 1
                    T01[(ch0, mk0, ch1, mk1, i2)] = L0[(ch0, mk0, ch1 * g + off1, i2)]
                else:
                    lsb1 = mk1 & -mk1
                    T01[(ch0, mk0, ch1, mk1, i2)] = c.XOR(
                        T01[(ch0, mk0, ch1, mk1 ^ lsb1, i2)],
                        T01[(ch0, mk0, ch1, lsb1, i2)],
                    )
    T02 = {}
    for i1 in range(m):
        for ch0, mk0 in cm_all:
            for ch2, mk2 in cm_all:
                if mk0.bit_count() == 1:
                    off0 = mk0.bit_length() - 1
                    T02[(ch0, mk0, ch2, mk2, i1)] = L2[(ch2, mk2, ch0 * g + off0, i1)]
                elif mk2.bit_count() == 1:
                    off2 = mk2.bit_length() - 1
                    T02[(ch0, mk0, ch2, mk2, i1)] = L0[(ch0, mk0, i1, ch2 * g + off2)]
                else:
                    lsb2 = mk2 & -mk2
                    T02[(ch0, mk0, ch2, mk2, i1)] = c.XOR(
                        T02[(ch0, mk0, ch2, mk2 ^ lsb2, i1)],
                        T02[(ch0, mk0, ch2, lsb2, i1)],
                    )
    T12 = {}
    for i0 in range(m):
        for ch1, mk1 in cm_all:
            for ch2, mk2 in cm_all:
                if mk1.bit_count() == 1:
                    off1 = mk1.bit_length() - 1
                    T12[(ch1, mk1, ch2, mk2, i0)] = L2[(ch2, mk2, i0, ch1 * g + off1)]
                elif mk2.bit_count() == 1:
                    off2 = mk2.bit_length() - 1
                    T12[(ch1, mk1, ch2, mk2, i0)] = L1[(ch1, mk1, i0, ch2 * g + off2)]
                else:
                    lsb2 = mk2 & -mk2
                    T12[(ch1, mk1, ch2, mk2, i0)] = c.XOR(
                        T12[(ch1, mk1, ch2, mk2 ^ lsb2, i0)],
                        T12[(ch1, mk1, ch2, lsb2, i0)],
                    )
    return T01, T02, T12


def build_answer_tiled(c, fetched_by_block, B, t, s, g):
    """Server Answer_j XOR accumulation circuit (proof.md §4.3): exact B*m*b*(C(B-1,2)*K^2 - 1) XOR gates."""
    m = 1 << t; b = 1 << s; K = m // g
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


def build_reconstruct_tiled(c, oh_w, a1_w, a2_w, cw_w, b):
    """Client Reconstruct circuit (proof.md §4.4): b parallel word-bit accumulators + MUX(b, 1).
    Exact gate count: 3*B*m*b + 2*b - 3 (0 standalone NOTs)."""
    bm = len(oh_w)
    assert len(a1_w) == bm * b and len(a2_w) == bm * b
    word_bits = []
    for j in range(b):
        acc = c.AND(oh_w[0], c.XOR(a1_w[j], a2_w[j]))
        for q in range(1, bm):
            acc = c.XOR(acc, c.AND(oh_w[q], c.XOR(a1_w[q * b + j], a2_w[q * b + j])))
        word_bits.append(acc)
    cur = list(word_bits)
    for sel in cw_w:
        nxt = []
        for i in range(0, len(cur), 2):
            lo, hi = cur[i], cur[i + 1]
            nxt.append(c.XOR(lo, c.AND(sel, c.XOR(lo, hi))))
        cur = nxt
    assert len(cur) == 1
    return cur[0]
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
    """Mechanically verify BOTH exact colex-membership functional correctness (member_lits & T_pre) AND
    the whole-range simulation invariant (I1)-(I3) of proof.md §4.2 on EVERY valid rank s in [0, C(m, k))
    and EVERY step p = m - 1 .. 0 of build_unrank_state(m, k)."""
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
    # Exhaustive functional comparison of returned member_lits AND T_pre against exact colex_subsets(m, k)!
    subs = colex_subsets(m, k)
    assert len(subs) == cap
    got_mem = [(val[w] ^ (mk if ng else 0)) for w, ng in member_lits]
    want_mem = [0] * m
    want_t2 = [0] * m
    want_t3 = [0] * m
    for rk, S in enumerate(subs):
        bit = 1 << rk
        b1, b2, b3 = S
        want_mem[b1] |= bit
        want_mem[b2] |= bit
        want_mem[b3] |= bit
        for p in range(m):
            rem_cnt = (1 if b1 <= p else 0) + (1 if b2 <= p else 0) + (1 if b3 <= p else 0)
            if rem_cnt == 2:
                want_t2[p] |= bit
            elif rem_cnt == 3:
                want_t3[p] |= bit
    assert got_mem == want_mem, ("FUNC-MEM", m, k)
    for p in range(m):
        (w2, n2), (w3, n3) = T_pre[p]
        got2 = val[w2] ^ (mk if n2 else 0)
        got3 = val[w3] ^ (mk if n3 else 0)
        assert got2 == want_t2[p], ("FUNC-T2", m, k, p)
        assert got3 == want_t3[p], ("FUNC-T3", m, k, p)

    cur_t = [k] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, r5b_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                if tf >= 2 or not r5b_snap:
                    assert got == (1 if ts == tf else 0), ("I1", m, k, rk, p, tf, ts, got)
                else:
                    if ts == 1:
                        assert got == 1, ("I1-r5b-1", m, k, rk, p)
                    elif ts == 0:
                        assert got == 0, ("I1-r5b-0", m, k, rk, p)
                    elif rs < p:
                        assert got == 1, ("I1-r5b-hi", m, k, rk, p, ts, rs)
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), (
                "I3", m, k, rk, p, ts, rs, s_bus, iv_snap.get(ts)
            )
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0, ("I2-pow2", m, k, rk, p, ts, rs, s_lo)
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()), ("I2-pend", m, k, rk, p, ts, j_sh, pend_snap.get(ts))
                    assert rs >= comb(p, ts) and rs < diff, ("I2-contract", m, k, rk, p, ts, rs, s_lo)
                if ts in msb_snap and msb_snap[ts] == (w_ts - 1, comb(p, ts)):
                    assert ((s_lo >> (w_ts - 1)) & 1) == (1 if rs >= comb(p, ts) else 0), ("I2-msb", m, k, rk, p, ts)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)






UNRANK_SMALL_CASES = [(6, 3), (7, 3), (8, 3), (9, 3), (10, 3), (12, 3), (15, 3), (16, 3)]
PARAMS = [(32, 6, 3, 8), (63, 5, 3, 8), (26, 6, 4, 8)]  # headline: (32, 6, 3, 8) -> W*C = 2.816e13, W*L = 8.538e13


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
    per_par = {}
    for B, t, s, g in target_params:
        bc = {}
        build_query(B, t, _branch_counts=bc)
        for name, cnt in bc.items():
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


def _check_restricted_and_nonunrank_odc(c, outputs, idx_wires, n_vecs, u_max_id=-1):
    """Exact bit-sliced ODC check over all n_vecs inputs:
      - restricted ({0, 1, a, ~a, b, ~b}) on ALL gates;
      - full non-descendant existing-wire replacement on all gates with id > u_max_id (if u_max_id >= 0).
    """
    mask = (1 << n_vecs) - 1
    cols = {}
    for bi, w in enumerate(idx_wires):
        half = 1 << bi
        blk = ((1 << half) - 1) << half
        step = half << 1
        reps = (n_vecs + step - 1) // step
        cols[w] = _rep_bits(blk, step, reps) & mask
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
    gates = [i for i, nd in enumerate(c.nodes) if nd[0] == "g"]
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
            for w in range(n_nodes):
                if w == g_id or w in desc[g_id]:
                    continue
                cv = base[w] & obs
                assert cv != gv and ((~base[w]) & obs) != gv, f"global-wire-replaceable non-unrank gate {g_id} by {w}"
        checked += 1
    return checked


def verify_gdec_kind3():
    """Exhaustive functional & global kind-3 irredundancy check on build_gated_onehot_pow2_lits for t = 1..8."""
    checked = 0
    for t in range(1, 9):
        c = Circuit()
        en = c.input()
        xb = [c.input() for _ in range(t)]
        outs = [w for w, _ in build_gated_onehot_pow2_lits(c, xb, (en, 0))]
        assert c.size(outs) == GDec(t) and len(c.nodes) - (t + 1) == GDec(t)
        assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
        n_vecs = 1 << (t + 1)
        cols = {}
        for bi, w in enumerate([en] + xb):
            half = 1 << bi
            blk = ((1 << half) - 1) << half
            cols[w] = _rep_bits(blk, half << 1, n_vecs // (half << 1))
        got = _eval_sliced(c, cols, outs, n_vecs)
        for j in range(1 << t):
            want = 1 << (2 * j + 1)
            assert got[j] == want
        checked += _check_restricted_and_nonunrank_odc(c, outs, [en] + xb, n_vecs, u_max_id=0)
    return checked


def verify_query_small(B, t):
    """Exhaustive functional + restricted ODC + non-unrank global kind-3 check on Query_ind(B, t)."""
    H = comb(B, 3)
    Lblk = 1 << t
    m = B * Lblk
    rb = (H - 1).bit_length()
    c = Circuit()
    x1_w = [c.input() for _ in range(t)]
    x2_w = [c.input() for _ in range(t)]
    x3_w = [c.input() for _ in range(t)]
    s_w = [c.input() for _ in range(rb)]
    active_lits, T_pre = build_unrank_state(c, s_w, B, 3)
    u_max_id = len(c.nodes) - 1
    d12 = [c.XOR(x1_w[j], x2_w[j]) for j in range(t)]
    d13 = [c.XOR(x1_w[j], x3_w[j]) for j in range(t)]
    d23 = [c.XOR(x2_w[j], x3_w[j]) for j in range(t)]
    oh_w = []
    for p in range(B):
        t2_lit, t3_lit = T_pre[p]
        if p == 0:
            coord = x1_w
        elif p == 1:
            coord = [_xor_lit(c, (x1_w[j], 0), _and_lit(c, t2_lit, (d12[j], 0)))[0] for j in range(t)]
        elif p <= B - 3:
            coord = [
                _xor_lit(c, _xor_lit(c, (x1_w[j], 0), _and_lit(c, t2_lit, (d12[j], 0))), _and_lit(c, t3_lit, (d13[j], 0)))[0]
                for j in range(t)
            ]
        elif p == B - 2:
            coord = [_xor_lit(c, (x2_w[j], 0), _and_lit(c, t3_lit, (d23[j], 0)))[0] for j in range(t)]
        else:
            coord = x3_w
        lits = build_gated_onehot_pow2_lits(c, coord, active_lits[p])
        oh_w.extend([w for w, _ in lits])
    assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
    assert c.size(oh_w) == GQ_formula(B, t) - m
    n_vecs = H * (Lblk ** 3)
    ins = x1_w + x2_w + x3_w + s_w
    cols = {}
    mask = (1 << n_vecs) - 1
    for bi, w in enumerate(ins):
        half = 1 << bi
        blk = ((1 << half) - 1) << half
        step = half << 1
        cols[w] = _rep_bits(blk, step, (n_vecs + step - 1) // step) & mask
    got = _eval_sliced(c, cols, oh_w, n_vecs)
    triples = colex_triples(B)
    want = [0] * m
    for iv in range(n_vecs):
        x1 = iv & (Lblk - 1)
        x2 = (iv >> t) & (Lblk - 1)
        x3 = (iv >> (2 * t)) & (Lblk - 1)
        sv = iv >> (3 * t)
        b1, b2, b3 = triples[sv]
        bit = 1 << iv
        want[b1 * Lblk + x1] |= bit
        want[b2 * Lblk + x2] |= bit
        want[b3 * Lblk + x3] |= bit
    assert got == want
    return _check_restricted_and_nonunrank_odc(c, oh_w, ins, n_vecs, u_max_id=u_max_id) + n_vecs



def verify_preprocess_triple_supports(m, g):
    """Verify exact gate count 3*m*(Q_G - K - m)*(Q_G - K), zero NOTs, exact bilinear outputs,
    and strict uniqueness of Cartesian-product linear supports for EVERY wire in build_preprocess_triple."""
    K = m // g; Q_G = K * (1 << g)
    c = Circuit()
    x_w = [c.input() for _ in range(m ** 3)]
    T01, T02, T12 = build_preprocess_triple(c, x_w, m, g)
    exp_gp = 3 * m * (Q_G - K - m) * (Q_G - K)
    all_outs = list(T01.values()) + list(T02.values()) + list(T12.values())
    assert c.size(all_outs) == exp_gp and len(c.nodes) - len(x_w) == exp_gp
    assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
    # Track exact linear support bitmask over 0..m^3 - 1
    sup = {x_w[idx]: (1 << idx) for idx in range(m ** 3)}
    seen = set(sup.values())
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            assert nd[1] == 0b0110
            sa, sb = sup[nd[2]], sup[nd[3]]
            assert (sa & sb) == 0
            so = sa ^ sb
            assert so not in seen, f"Duplicate linear support at gate {i}"
            seen.add(so)
            sup[i] = so
    # Verify exact functional output on T01, T02, T12!
    for (ch0, mk0, ch1, mk1, i2), w_id in T01.items():
        want = 0
        for o0 in range(g):
            if (mk0 >> o0) & 1:
                for o1 in range(g):
                    if (mk1 >> o1) & 1:
                        want |= 1 << (((ch0 * g + o0) * m + (ch1 * g + o1)) * m + i2)
        assert sup[w_id] == want
    for (ch0, mk0, ch2, mk2, i1), w_id in T02.items():
        want = 0
        for o0 in range(g):
            if (mk0 >> o0) & 1:
                for o2 in range(g):
                    if (mk2 >> o2) & 1:
                        want |= 1 << (((ch0 * g + o0) * m + i1) * m + (ch2 * g + o2))
        assert sup[w_id] == want
    for (ch1, mk1, ch2, mk2, i0), w_id in T12.items():
        want = 0
        for o1 in range(g):
            if (mk1 >> o1) & 1:
                for o2 in range(g):
                    if (mk2 >> o2) & 1:
                        want |= 1 << ((i0 * m + (ch1 * g + o1)) * m + (ch2 * g + o2))
        assert sup[w_id] == want
    return len(seen)


def verify_e2e_tiled_small():
    """End-to-end 2-server PIR verification using ACTUAL build_preprocess_triple tables +
    Answer/Reconstruct exact gate counts + global §5 kind-3 non-descendant wire-replacement
    irredundancy check of ALL 3*B*m*b + 2*b - 3 gates of Reconstruct on K_6^(3), m=4, b=2, g=2."""
    B, t, s, g = 6, 2, 1, 2
    m = 1 << t; b = 1 << s; K = m // g
    triples = sorted(combinations(range(B), 3), key=lambda tr: (tr[2], tr[1], tr[0]))
    tr_to_idx = {tr: idx for idx, tr in enumerate(triples)}
    pairs = list(combinations(range(B), 2))
    # 1. Build Answer and Reconstruct circuits and assert exact gate counts
    c_ans = Circuit()
    n_terms = comb(B - 1, 2) * (K * K)
    fetched = {(p, xp, j): [c_ans.input() for _ in range(n_terms)] for p in range(B) for xp in range(m) for j in range(b)}
    D_out = build_answer_tiled(c_ans, fetched, B, t, s, g)
    assert c_ans.size(D_out) == GA_formula(B, t, s, g)
    assert sum(1 for nd in c_ans.nodes if nd[0] == "not") == 0

    c_rec = Circuit()
    oh_r = [c_rec.input() for _ in range(B * m)]
    a1_r = [c_rec.input() for _ in range(B * m * b)]
    a2_r = [c_rec.input() for _ in range(B * m * b)]
    cw_r = [c_rec.input() for _ in range(s)]
    out_r = build_reconstruct_tiled(c_rec, oh_r, a1_r, a2_r, cw_r, b)
    assert c_rec.size([out_r]) == GR_formula(B, t, s)
    assert sum(1 for nd in c_rec.nodes if nd[0] == "not") == 0

    # 2. Build ACTUAL preprocessed pair tables using build_preprocess_triple on a deterministic database!
    cp = Circuit()
    xp_in = [cp.input() for _ in range(m ** 3)]
    T01_c, T02_c, T12_c = build_preprocess_triple(cp, xp_in, m, g)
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

    # Evaluate build_preprocess_triple for every (triple, word_bit) and assemble pair tables!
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

    def eval_tiled_answer_from_tables(u_vec):
        # Chunk masks for each block
        cm = [[sum(u_vec[p * m + ch * g + o] << o for o in range(g)) for ch in range(K)] for p in range(B)]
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

    cq, idx_w, coins, oh_w, q2_w = build_query(B, t)
    checked = 0
    for tr_idx in (0, 3, 10, 19):
        tr = triples[tr_idx]
        for i0, i1, i2 in ((0, 0, 0), (1, 2, 3), (3, 1, 2)):
            iv = i0 + m * (i1 + m * (i2 + m * tr_idx))
            i_bits = [(iv >> k) & 1 for k in range(len(idx_w))]
            u1 = [((tr_idx + q) & 1) for q in range(B * m)]
            q_res = cq.evaluate(i_bits + u1, oh_w + q2_w)
            oh = q_res[:B * m]
            u2 = q_res[B * m:]
            a1 = eval_tiled_answer_from_tables(u1)
            a2 = eval_tiled_answer_from_tables(u2)
            for j in range(b):
                got = c_rec.evaluate(oh + a1 + a2 + [j], [out_r])[0]
                assert got == db[(tr, i0, i1, i2, j)]
                checked += 1

    # 3. Mechanical global §5 kind-3 non-descendant existing-wire replacement check on ALL 3*B*m*b + 2*b - 3
    #    gates of Reconstruct over honest executions of K_6^(3), m=4, b=2!
    def eval_ans_sparse(x_ones, u_vec):
        # x_ones: list of (tr, i0, i1, i2, j)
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
        vec = oh + a1 + a2 + [cw]
        key = tuple(vec)
        if key not in seen_tr:
            seen_tr.add(key)
            traces.append(vec)

    for cw in (0, 1):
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
                add_exec(tr, offs, (), [(tr, *offs, 0), (tr, *offs, 1)], cw)
                add_exec(tr, offs, (), (), cw)
                so = tuple((o ^ 1) if tr[k_i] == p else o for k_i, o in enumerate(offs))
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
    assert len(gates) == GR_formula(B, t, s)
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
    # 1. Exhaustive (I1)-(I3) invariant + exact colex-membership functional check on build_unrank_state(B, 3)
    for B, k in UNRANK_SMALL_CASES:
        checked += check_unrank_invariant(B, k)
    checked += check_unrank_invariant(32, 3)  # exhaustive on headline B = 32 (all 4,960 ranks!)
    # 2. Exhaustive functional + restricted ODC + non-unrank global kind-3 check on small Query_ind(B, t)
    for B, t in [(6, 1), (7, 1), (8, 1), (8, 2), (9, 1), (10, 1)]:
        checked += verify_query_small(B, t)
    # 3. Exhaustive global kind-3 check on GDec(t) for t = 1..8 (including headline t = 6)
    checked += verify_gdec_kind3()
    # 4. Restricted ODC check on headline build_unrank_state(32, 3) over all 4,960 valid ranks
    H32 = comb(32, 3); rb32 = (H32 - 1).bit_length()
    c32 = Circuit(); s32 = [c32.input() for _ in range(rb32)]
    al32, tp32 = build_unrank_state(c32, s32, 32, 3)
    roots32 = list(dict.fromkeys(
        [w for w, _ in al32 if w >= 0]
        + [tp32[p][0][0] for p in range(1, 30) if tp32[p][0][0] >= 0]
        + [tp32[p][1][0] for p in range(2, 31) if tp32[p][1][0] >= 0]
    ))
    assert c32.size(roots32) == U_unrank(32) == 1081
    checked += _check_restricted_and_nonunrank_odc(c32, roots32, s32, H32, u_max_id=-1)
    # 5. Exact preprocessing gate count & strict Cartesian-product linear support uniqueness
    checked += verify_preprocess_triple_supports(4, 2)
    checked += verify_preprocess_triple_supports(6, 3)
    # 6. End-to-end tiled PIR (via build_preprocess_triple) + Answer/Reconstruct exact counts + global Reconstruct kind-3
    checked += verify_e2e_tiled_small()
    # 7. Exact Query gate count & zero NOTs on PARAMS
    for B, t, s, g in PARAMS:
        c, idx_w, coins, oh_w, q2_w = build_query(B, t)
        assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
        assert c.size(oh_w + q2_w) == GQ_formula(B, t)
        checked += len(oh_w)
    return checked


def point(B, t, s, g, w=W):
    assert B >= 6 and t >= 2 and s >= 0 and g >= 1
    m = 1 << t; b = 1 << s
    assert m % g == 0
    K = m // g
    Q_G = K * (1 << g)
    H = comb(B, 3)
    P_pairs = comb(B, 2)
    n0 = H * (m ** 3) * b
    eb = (B - 2) * m * b
    r_blk = (eb + w - 1) // w
    S = P_pairs * (Q_G ** 2) * r_blk * w
    R = P_pairs * (K ** 2) * r_blk
    U = P_pairs * (K ** 2) * eb
    server = dict(
        S=S, R=R, B=R, U=U,
        GA=GA_formula(B, t, s, g),
        GP=GP_formula(B, t, s, g),
        Cq=B * m,
        Ca=B * m * b,
    )
    return dict(
        id=f"k{B}_t{t}s{s}_g{g}",
        family="wy-tiled-block-3",
        variant="wy-kb3-tile",
        params=dict(B=B, t=t, s=s, g=g),
        source_stated=True,
        n0=n0,
        servers=[dict(server), dict(server)],
        GQ=GQ_formula(B, t),
        GR=GR_formula(B, t, s),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(B, t, s, g, w) for B, t, s, g in PARAMS]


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
