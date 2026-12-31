"""Cost script: Complete K_B^(3) block-partitioned degree-3 Woodruff-Yekhanin PIR (wy-kb3, rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates the exact cost theorem of proof.md (§0, §5)
for the complete 3-uniform hypergraph K_B^(3) on B >= 6 blocks of size L_blk = 2^t (t >= 1):
    H = C(B, 3) triples,  m = B * 2^t,  n_0 = H * 2^(3t).
Headline point at n = 10^10 bits: (B, t) = (32, 7) (K_32^(3), L_blk = 128, m = 4,096, n_0 = 10,401,873,920, pad),
achieving C = 8,192 bits, L = 23,609 gates, C*L = 193,404,928, S = P = 10,401,873,920, W = 52,039,839,744.

Query reuses the internal remaining-weight state wires (T[2], T[3]) of build_unrank_state(B, 3) directly as
per-block slot-selection controls (0 extra selector gates, 0 standalone NOT gates) and uses recursive
gated power-of-two decoders GDec(t).

Parameters: integers B >= 6, t >= 1. Put L_blk = 2^t, H = C(B, 3), m = B * L_blk, n_0 = H * L_blk^3.
    per server (both identical):
      S = n_0,  R = B_blk = ceil(n_0 / w),  U = n_0,
      GA = 4 * n_0 + 4 * C(B - 1, 2) * L_blk^2 - m,
      GP = 0,  Cq = m,  Ca = m
    client:
      GQ = U(B, 3) + (4 * B - 9) * t + B * GDec(t) + m
      GR = 3 * m - 1
    errors: perfect correctness (kc = p), perfect one-server privacy (kp = p).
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


def GA_formula(B, t):
    """Exact gate count GA_j for K_B^(3) (B >= 6, t >= 1, proof.md §0, §4.3)."""
    Lblk = 1 << t
    n0 = comb(B, 3) * (Lblk ** 3)
    return 4 * n0 + 4 * comb(B - 1, 2) * (Lblk ** 2) - B * Lblk


def GR_formula(B, t):
    """Exact gate count GR for K_B^(3) (B >= 6, t >= 1, proof.md §0, §4.4)."""
    return 3 * B * (1 << t) - 1


def colex_triples(B):
    """All C(B, 3) 3-subsets (b1 < b2 < b3) of {0..B-1} in colexicographic order."""
    return sorted(combinations(range(B), 3), key=lambda tr: (tr[2], tr[1], tr[0]))


def build_answer(c, x_wires, u_w, B, t):
    """Factored partial-derivative circuit Answer_j of proof.md §4.3 for K_B^(3) (B >= 6, t >= 1)."""
    Lblk = 1 << t
    m = B * Lblk
    triples = colex_triples(B)

    def xat(idx, x1, x2, x3):
        return x_wires[x1 + Lblk * (x2 + Lblk * (x3 + Lblk * idx))]

    by_pplus = {}
    by_pminus = {}
    for idx, (b1, b2, b3) in enumerate(triples):
        by_pplus.setdefault((b1, b2), []).append((b3, idx))
        by_pminus.setdefault((b2, b3), []).append((b1, idx))

    U_tbl = {}
    for (b1, b2), lst in by_pplus.items():
        mat = [[None] * Lblk for _ in range(Lblk)]
        for x1 in range(Lblk):
            for x2 in range(Lblk):
                acc = None
                for b3, idx in lst:
                    for x3 in range(Lblk):
                        term = c.AND(xat(idx, x1, x2, x3), u_w[b3 * Lblk + x3])
                        acc = term if acc is None else c.XOR(acc, term)
                mat[x1][x2] = acc
        U_tbl[(b1, b2)] = mat

    V_tbl = {}
    for (b2, b3), lst in by_pminus.items():
        mat = [[None] * Lblk for _ in range(Lblk)]
        for x2 in range(Lblk):
            for x3 in range(Lblk):
                acc = None
                for b1, idx in lst:
                    for x1 in range(Lblk):
                        term = c.AND(xat(idx, x1, x2, x3), u_w[b1 * Lblk + x1])
                        acc = term if acc is None else c.XOR(acc, term)
                mat[x2][x3] = acc
        V_tbl[(b2, b3)] = mat

    D_w = [None] * m
    for p in range(B):
        p_as_1 = [b2 for b2 in range(p + 1, B - 1)]
        p_as_2 = [b1 for b1 in range(0, p)] if p <= B - 2 else []
        p_as_3 = [b2 for b2 in range(1, p)]
        for xp in range(Lblk):
            acc = None
            for b2 in p_as_1:
                mat = U_tbl[(p, b2)]
                for x2 in range(Lblk):
                    term = c.AND(mat[xp][x2], u_w[b2 * Lblk + x2])
                    acc = term if acc is None else c.XOR(acc, term)
            for b1 in p_as_2:
                mat = U_tbl[(b1, p)]
                for x1 in range(Lblk):
                    term = c.AND(mat[x1][xp], u_w[b1 * Lblk + x1])
                    acc = term if acc is None else c.XOR(acc, term)
            for b2 in p_as_3:
                mat = V_tbl[(b2, p)]
                for x2 in range(Lblk):
                    term = c.AND(mat[x2][xp], u_w[b2 * Lblk + x2])
                    acc = term if acc is None else c.XOR(acc, term)
            D_w[p * Lblk + xp] = acc
    return D_w


def build_reconstruct(c, oh_w, a1_w, a2_w):
    """XOR-first indicator reconstruction circuit of proof.md §4.4: XOR_q (oh[q] & (a1[q] ^ a2[q]))."""
    m = len(oh_w)
    acc = c.AND(oh_w[0], c.XOR(a1_w[0], a2_w[0]))
    for q in range(1, m):
        acc = c.XOR(acc, c.AND(oh_w[q], c.XOR(a1_w[q], a2_w[q])))
    return acc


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


UNRANK_SMALL_CASES = [(6, 3), (7, 3), (8, 3), (9, 3), (10, 3), (12, 3), (15, 3), (16, 3)]
PARAMS = [(17, 8), (32, 7), (63, 6)]  # headline: (32, 7) (K_32^(3), L_blk = 128, m = 4,096, C = 8,192, L = 23,609)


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
    for B, t in target_params:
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


def verify_reconstruct_honest_witnesses(B, t):
    """Mechanically verify end-to-end PIR correctness AND global §5 kind-3 non-descendant existing-wire
    replacement irredundancy of ALL 3*m - 1 gates of Reconstruct on honest executions of K_B^(3)."""
    Lblk = 1 << t
    m = B * Lblk
    triples = colex_triples(B)
    tr_to_idx = {tr: idx for idx, tr in enumerate(triples)}
    n0 = len(triples) * (Lblk ** 3)
    assert triples[0] == (0, 1, 2)
    c_ans = Circuit()
    x_w = [c_ans.input() for _ in range(n0)]
    u_w = [c_ans.input() for _ in range(m)]
    D_w = build_answer(c_ans, x_w, u_w, B, t)
    assert c_ans.size(D_w) == GA_formula(B, t)
    assert sum(1 for nd in c_ans.nodes if nd[0] == "not") == 0

    def eval_ans(x_vec, u_vec):
        return c_ans.evaluate(x_vec + u_vec, D_w)

    def idx_of(tr, x1, x2, x3):
        return x1 + Lblk * (x2 + Lblk * (x3 + Lblk * tr_to_idx[tr]))

    c_rec = Circuit()
    oh_r = [c_rec.input() for _ in range(m)]
    a1_r = [c_rec.input() for _ in range(m)]
    a2_r = [c_rec.input() for _ in range(m)]
    out_r = build_reconstruct(c_rec, oh_r, a1_r, a2_r)
    assert c_rec.size([out_r]) == GR_formula(B, t)

    # Collect honest execution traces (oh, a1, a2) from all proof §4.4 separation witnesses + E2E PIR checks!
    traces = []
    seen_traces = set()

    def add_exec(tr_q, xq1, xq2, xq3, u_ones, x_ones):
        oh = [0] * m
        oh[tr_q[0] * Lblk + xq1] = 1
        oh[tr_q[1] * Lblk + xq2] = 1
        oh[tr_q[2] * Lblk + xq3] = 1
        u1 = [0] * m
        for pos in u_ones:
            u1[pos] = 1
        u2 = [u1[j] ^ oh[j] for j in range(m)]
        x_vec = [0] * n0
        for xi in x_ones:
            x_vec[xi] = 1
        a1 = eval_ans(x_vec, u1)
        a2 = eval_ans(x_vec, u2)
        tgt_bit = x_vec[idx_of(tr_q, xq1, xq2, xq3)]
        got_bit = c_rec.evaluate(oh + a1 + a2, [out_r])[0]
        assert got_bit == tgt_bit, "E2E PIR mismatch"
        key = tuple(oh + a1 + a2)
        if key not in seen_traces:
            seen_traces.add(key)
            traces.append(oh + a1 + a2)

    # 1. All-zero database across diverse queries (separates 1, ~w, oh, ~oh)
    for tr in ((0, 1, 2), (0, 2, 3), (1, 2, 3), (0, 1, B - 1), (B - 3, B - 2, B - 1)):
        add_exec(tr, 0, 0, 0, (), ())
    # 2. Per-coordinate witnesses covering every d[q], p[q], acc[q] against every non-descendant wire!
    for q in range(m):
        p = q // Lblk
        xp = q % Lblk
        # Pick a triple containing p as b1 (if p <= B-3), else as b3 with (0,1,p) and (2,3,p)
        if p <= B - 3:
            tr1 = (p, B - 2, B - 1)
            q_off = (xp, 0, 0)
            alt_b = [b for b in range(B) if b not in tr1]
            tr2 = (p, alt_b[0], alt_b[1])
            tr2_s = tuple(sorted(tr2))
            q_off2 = tuple(xp if b == p else 0 for b in tr2_s)
        else:
            tr1 = (0, 1, p)
            q_off = (0, 0, xp)
            tr2_s = (2, 3, p)
            q_off2 = (0, 0, xp)
        for tr, offs in ((tr1, q_off), (tr2_s, q_off2)):
            tgt_i = idx_of(tr, *offs)
            # u = 0, x = e_tgt (a1 = 0 everywhere, a2 = 1 on Q)
            add_exec(tr, *offs, (), (tgt_i,))
            # u = 1_Q, x = e_tgt (a2 = 0 everywhere, a1 = 1 on Q)
            Q_pos = [tr[0] * Lblk + offs[0], tr[1] * Lblk + offs[1], tr[2] * Lblk + offs[2]]
            add_exec(tr, *offs, Q_pos, (tgt_i,))
            # x = 0 at this query
            add_exec(tr, *offs, (), ())
            # oh[q] = 0 with d[q] = 1 (shift queried offset in block p by ^1, keep x at tgt_i)
            s_offs = tuple((o ^ 1) if tr[k] == p else o for k, o in enumerate(offs))
            add_exec(tr, *s_offs, (), (tgt_i,))
            Q_s = [tr[0] * Lblk + s_offs[0], tr[1] * Lblk + s_offs[1], tr[2] * Lblk + s_offs[2]]
            add_exec(tr, *s_offs, Q_s, (tgt_i,))
            # Complementary triple omitting p (for d[q]/p[q] vs acc[r] when q1 <= r < q2)
            if p >= B - 2:
                other_b = next(b for b in range(B) if b not in tr)
                tr_c = tuple(sorted((tr[0], tr[1], other_b)))
                c_offs = tuple(0 for _ in range(3))
                add_exec(tr, *offs, (other_b * Lblk,), (idx_of(tr_c, *c_offs),))
    # Extra triples for acc[q] vs d[r]/p[r] on r = 0 and small q < 2*Lblk
    add_exec((0, 1, 2), 1, 0, 0, (), (idx_of((0, 1, 2), 1, 0, 0),))
    add_exec((0, 2, 3), 0, 0, 0, (), (idx_of((0, 2, 3), 0, 0, 0),))
    add_exec((0, 2, 3), 0, 0, 0, (0, 2 * Lblk, 3 * Lblk), (idx_of((0, 2, 3), 0, 0, 0),))
    add_exec((1, 2, 3), 0, 0, 0, (), (idx_of((1, 2, 3), 0, 0, 0),))

    # Mechanically verify GLOBAL non-descendant wire-replacement irredundancy for ALL 3*m - 1 gates!
    n_vec = len(traces)
    mask = (1 << n_vec) - 1
    n_in = 3 * m
    cols = {}
    for bi in range(n_in):
        cols[bi] = sum((1 << vi) for vi, trv in enumerate(traces) if trv[bi])
    base = _eval_all_sliced(c_rec, cols, n_vec)
    n_nodes = len(c_rec.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c_rec.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i)
                desc[u].update(desc[i])
    gates = [i for i, nd in enumerate(c_rec.nodes) if nd[0] == "g"]
    assert len(gates) == GR_formula(B, t)
    for g_id in gates:
        v2 = dict(base)
        v2[g_id] = (~base[g_id]) & mask
        for j in range(g_id + 1, n_nodes):
            nd = c_rec.nodes[j]
            if nd[0] == "g":
                v2[j] = _slice(nd[1], v2[nd[2]], v2[nd[3]], mask)
        obs = base[out_r] ^ v2[out_r]
        assert obs != 0, f"Reconstruct dead gate {g_id}"
        gv = base[g_id] & obs
        assert gv != 0 and gv != obs, f"Reconstruct const-replaceable gate {g_id}"
        for w in range(n_nodes):
            if w == g_id or w in desc[g_id]:
                continue
            cv = base[w] & obs
            assert cv != gv and ((~base[w]) & obs) != gv, (
                f"Reconstruct gate {g_id} replaceable by wire {w} on B={B}, t={t}"
            )
    return n_vec * len(gates)


def small_case_test():
    checked = 0
    # 1. Exhaustive (I1)-(I3) invariant + exact colex-membership functional check on build_unrank_state(B, 3)
    for B, k in UNRANK_SMALL_CASES:
        checked += check_unrank_invariant(B, k)
    checked += check_unrank_invariant(32, 3)  # exhaustive on headline B = 32 (all 4,960 ranks!)
    # 2. Exhaustive functional + restricted ODC + non-unrank global kind-3 check on small Query_ind(B, t)
    for B, t in [(6, 1), (7, 1), (8, 1), (8, 2), (9, 1), (10, 1)]:
        checked += verify_query_small(B, t)
    # 3. Exhaustive global kind-3 check on GDec(t) for t = 1..8 (including headline t = 7)
    checked += verify_gdec_kind3()
    # 4. Restricted ODC check on headline build_unrank_state(32, 3) over all 4,960 valid ranks
    H32 = comb(32, 3)
    rb32 = (H32 - 1).bit_length()
    c32 = Circuit()
    s32 = [c32.input() for _ in range(rb32)]
    al32, tp32 = build_unrank_state(c32, s32, 32, 3)
    roots32 = list(dict.fromkeys(
        [w for w, _ in al32 if w >= 0]
        + [tp32[p][0][0] for p in range(1, 30) if tp32[p][0][0] >= 0]
        + [tp32[p][1][0] for p in range(2, 31) if tp32[p][1][0] >= 0]
    ))
    assert c32.size(roots32) == U_unrank(32) == 1081
    checked += _check_restricted_and_nonunrank_odc(c32, roots32, s32, H32, u_max_id=-1)
    # 5. Exact gate count & sampled functional check on PARAMS = [(17, 8), (32, 7), (63, 6)]
    for B, t in PARAMS:
        c, idx_w, coins, oh_w, q2_w = build_query(B, t)
        assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
        assert c.size(oh_w + q2_w) == GQ_formula(B, t)
        Lblk = 1 << t
        m = B * Lblk
        H = comb(B, 3)
        triples = colex_triples(B)
        for sample_s in (0, 1, H // 3, H // 2, H - 1):
            x1 = (sample_s * 17 + 3) & (Lblk - 1)
            x2 = (sample_s * 31 + 5) & (Lblk - 1)
            x3 = (sample_s * 47 + 7) & (Lblk - 1)
            iv = x1 + Lblk * (x2 + Lblk * (x3 + Lblk * sample_s))
            i_bits = [(iv >> b) & 1 for b in range(len(idx_w))]
            c_bits = [(iv + q) & 1 for q in range(m)]
            res = c.evaluate(i_bits + c_bits, oh_w + q2_w)
            b1, b2, b3 = triples[sample_s]
            want_pos = {b1 * Lblk + x1, b2 * Lblk + x2, b3 * Lblk + x3}
            for q in range(m):
                wb = 1 if q in want_pos else 0
                assert res[q] == wb and res[m + q] == (wb ^ c_bits[q])
            checked += 2 * m
    # 6. Exact Answer/Reconstruct gate counts and end-to-end PIR correctness on K_6^(3), t = 1 and t = 2
    checked += verify_reconstruct_honest_witnesses(6, 1)
    checked += verify_reconstruct_honest_witnesses(6, 2)
    return checked


# ----------------------------------------------------------------------------- cost theorem (§5)
def point(B, t, w=W):
    if B < 6 or t < 1:
        raise ValueError("needs integers B >= 6, t >= 1")
    Lblk = 1 << t
    H = comb(B, 3)
    m = B * Lblk
    n0 = H * (Lblk ** 3)
    R = (n0 + w - 1) // w
    server = dict(
        S=n0,
        R=R,
        B=R,
        U=n0,
        GA=GA_formula(B, t),
        GP=0,
        Cq=m,
        Ca=m,
    )
    return dict(
        id=f"k{B}t{t}",
        family="woodruff-yekhanin",
        variant="wy-kb3",
        params=dict(B=B, t=t),
        source_stated=True,
        n0=n0,
        servers=[dict(server), dict(server)],
        GQ=GQ_formula(B, t),
        GR=GR_formula(B, t),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(B, t, w) for B, t in PARAMS]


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
                  "C=%d" % C, "L=%d" % L, "C*L=%d" % (C * L), "P=%d" % (s["S"] + s["GP"]))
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
