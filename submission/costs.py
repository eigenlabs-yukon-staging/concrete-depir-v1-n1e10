"""Cost script: Unified half-space-plus-middle-layers finite-difference 2-server PIR (fd-halfspace-plus, rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates the exact cost theorem of proof.md (§0, §5)
for odd D >= 5 and delta in {0, 1}, putting m = 2*D + 1 + 2*delta, r = (D - 1) // 2, 4 KiB block width w = 32,768:
    n_0 = w * C(m, D),
    delta = 0 (m = 2*D + 1): M = 2^(2*D) + C(m, D),
    delta = 1 (m = 2*D + 3): M = 2^(2*D + 2) + C(m, D + 1) + C(m, D).
Each server stores {y in {0, 1}^m : |y| >= D} in M 4 KiB blocks:
  - upper half-space |y| >= D + 1 + delta (size 2^(m - 1)) at address (0, phi(y)), where
    phi(y)[p] = y[p] XNOR y[m - 1] (0 <= p <= m - 2),
  - for delta = 0: middle layer |y| == D at address (1, rank_colex(y)),
  - for delta = 1: layer |y| == D + 1 at address (1, rank_colex(y)) and layer |y| == D at
    address (1, C(m, D + 1) + rank_colex(y)) (valid since C(m, D + 1) + C(m, D) = C(m + 1, D + 1) < 2^(m - 1)).
Every y with |y| < D maps to (0, phi(y)) and is masked out on the client by g_j[E] = [|q_j XOR 1_E| >= D].
All V(m, r) read addresses are statically pairwise distinct on every query q_j since 2*r = D - 1 < m.

Parameters: odd integer D >= 5, delta in {0, 1}, m = 2*D + 1 + 2*delta, r = (D - 1) // 2, w = 32,768.
    per server (both identical):
      S = w * M,  R = B = V(m, r),  U = w * V(m, r),
      GA = A_plus(D, delta) (exact gate count of build_answer_plus(D, delta), 0 standalone NOTs),
      GP = w * Z_plus(D, delta), where Z_plus(D, delta) = D * (M - C(m, D)),
      Cq = m,  Ca = w * V(m, r)
    client:
      GQ = Q_plus(D, delta) = U(m, D) + m,
      GR = sum_{s=2..r} C(m, s) + 2*Pyr_plus(D, delta) + 2*(V(m, r) - 1) + w*(4*V(m, r) - 1) + 3*(w - 1)
    errors: perfect correctness (kc = p), perfect one-server privacy (kp = p).

Headline direct sum at n = 10^10 bits: 3 * m19D9 + 22 * m13D5 (S = 3.9969n <= 4.0n, W = 566,777,274).
"""
import gc
from itertools import combinations
from math import comb

W = 32768
ZERO, ONE = -1, -2


def V(m, r):
    return sum(comb(m, j) for j in range(r + 1))


def M_plus(D, delta):
    """Exact number of stored 4 KiB blocks for m = 2*D + 1 + 2*delta (delta in {0, 1})."""
    m = 2 * D + 1 + 2 * delta
    if delta == 0:
        return (1 << (m - 1)) + comb(m, D)
    if delta == 1:
        return (1 << (m - 1)) + comb(m, D + 1) + comb(m, D)
    raise ValueError("delta must be 0 or 1")


def Z_plus(D, delta):
    """Exact 1-bit truncated Mobius preprocessing XOR gate count: D * sum_{j=D+1..m} C(m, j)."""
    m = 2 * D + 1 + 2 * delta
    return D * (M_plus(D, delta) - comb(m, D))


class Circuit:
    """Unified unbounded-integer gate-level circuit builder (exact for arbitrary node counts >= 0).

    Uses parallel storage (op: bytearray, arg0/arg1: Python lists of unbounded ints) and the exact
    collision-free bijection key = (b * b + a) * 16 + table for 0 <= a < b and 0 <= table < 16.
    """
    def __init__(self):
        self.op = bytearray()    # 0 = in, 1..15 = 2-input gate table, 16 = not
        self.arg0 = []
        self.arg1 = []
        self.memo = {}
        self.inputs = []

    @property
    def nodes(self):
        out = []
        op, a0, a1 = self.op, self.arg0, self.arg1
        for i in range(len(op)):
            k = op[i]
            if k == 0:
                out.append(("in",))
            elif k == 16:
                out.append(("not", a0[i]))
            else:
                out.append(("g", k, a0[i], a1[i]))
        return out

    def input(self):
        idx = len(self.op)
        self.op.append(0)
        self.arg0.append(0)
        self.arg1.append(0)
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        if self.op[a] == 16:
            return self.arg0[a]
        key = -(a + 1)
        idx = self.memo.get(key)
        if idx is None:
            idx = len(self.op)
            self.op.append(16)
            self.arg0.append(a)
            self.arg1.append(0)
            self.memo[key] = idx
        return idx

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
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
        a_is_not = (self.op[a] == 16)
        b_is_not = (self.op[b] == 16)
        if (a_is_not and self.arg0[a] == b) or (b_is_not and self.arg0[b] == a):
            if a_is_not and self.arg0[a] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):
            if table == 0b1100: return a
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = (b * b + a) * 16 + table
        idx = self.memo.get(key)
        if idx is None:
            idx = len(self.op)
            self.op.append(table)
            self.arg0.append(a)
            self.arg1.append(b)
            self.memo[key] = idx
        return idx

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def count_nots(self):
        return self.op.count(16)

    def size(self, outputs):
        op, a0, a1 = self.op, self.arg0, self.arg1
        seen = bytearray(len(op))
        stack = [o for o in outputs if o >= 0]
        cnt = 0
        while stack:
            v = stack.pop()
            if seen[v]:
                continue
            seen[v] = 1
            k = op[v]
            if k == 0:
                continue
            cnt += 1
            u0 = a0[v]
            if not seen[u0]:
                stack.append(u0)
            if k != 16:
                u1 = a1[v]
                if not seen[u1]:
                    stack.append(u1)
        return cnt

    def evaluate(self, values, outputs):
        op, a0, a1 = self.op, self.arg0, self.arg1
        val = bytearray(len(op))
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i in range(len(op)):
            k = op[i]
            if k == 0:
                continue
            elif k == 16:
                val[i] = 1 - val[a0[i]]
            else:
                val[i] = (k >> (2 * val[a0[i]] + val[a1[i]])) & 1
        return [(0 if o == ZERO else (1 if o == ONE else val[o])) for o in outputs]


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


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None):
    """Uniform structural circuit for unrank_subset at every (m, D) (no size-capped pruning).

    Maintains physical state flags T ONLY for t in {1..D} together with sound per-true-state interval
    over-approximation `bus_iv[t*]` and exact pending Rule-4b shift set `pending_shifts[t*]`,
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

    for p in range(m - 1, -1, -1):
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
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]


# ----------------------------------------------------------------------------- fast signed-literal ops & Answer_j (§4.2)
_TBL_MAP = {}
for _t in range(16):
    for _na in (0, 1):
        for _nb in (0, 1):
            _t0 = 0
            _t1 = 0
            for _x in (0, 1):
                for _y in (0, 1):
                    if (_t >> (2 * (_x ^ _na) + (_y ^ _nb))) & 1:
                        _t0 |= 1 << (2 * _x + _y)
                    if (_t >> (2 * (_y ^ _na) + (_x ^ _nb))) & 1:
                        _t1 |= 1 << (2 * _x + _y)
            _TBL_MAP[(_t, _na, _nb, 0)] = _t0
            _TBL_MAP[(_t, _na, _nb, 1)] = _t1


def _lgate(c, table, la, lb, allow_neg_out=True):
    wa, na = la
    wb, nb = lb
    if wa < 0 or wb < 0:
        va = ((1 if wa == ONE else 0) ^ na) if wa < 0 else None
        vb = ((1 if wb == ONE else 0) ^ nb) if wb < 0 else None
        if va is not None and vb is not None:
            return (ONE, 0) if ((table >> (2 * va + vb)) & 1) else (ZERO, 0)
        if va is not None:
            g0 = (table >> (2 * va + nb)) & 1
            g1 = (table >> (2 * va + (1 ^ nb))) & 1
            if g0 == g1:
                return (ONE, 0) if g0 else (ZERO, 0)
            return (wb, 0) if (g0, g1) == (0, 1) else (wb, 1)
        g0 = (table >> (2 * na + vb)) & 1
        g1 = (table >> (2 * (1 ^ na) + vb)) & 1
        if g0 == g1:
            return (ONE, 0) if g0 else (ZERO, 0)
        return (wa, 0) if (g0, g1) == (0, 1) else (wa, 1)
    if wa == wb:
        g0 = (table >> (2 * na + nb)) & 1
        g1 = (table >> (2 * (1 ^ na) + (1 ^ nb))) & 1
        if g0 == g1:
            return (ONE, 0) if g0 else (ZERO, 0)
        return (wa, 0) if (g0, g1) == (0, 1) else (wa, 1)
    if wa > wb:
        tbl = _TBL_MAP[(table, na, nb, 1)]
        wa, wb = wb, wa
    else:
        tbl = _TBL_MAP[(table, na, nb, 0)]
    if tbl == 0:
        return (ZERO, 0)
    if tbl == 15:
        return (ONE, 0)
    if tbl == 0b1100:
        return (wa, 0)
    if tbl == 0b0011:
        return (wa, 1)
    if tbl == 0b1010:
        return (wb, 0)
    if tbl == 0b0101:
        return (wb, 1)
    if allow_neg_out and (tbl & 1):
        return (c.gate(tbl ^ 15, wa, wb), 1)
    return (c.gate(tbl, wa, wb), 0)


def _lAND(c, a, b, allow_neg_out=True): return _lgate(c, 0b1000, a, b, allow_neg_out)
def _lOR(c, a, b, allow_neg_out=True):  return _lgate(c, 0b1110, a, b, allow_neg_out)
def _lXOR(c, a, b, allow_neg_out=True): return _lgate(c, 0b0110, a, b, allow_neg_out)
def _lNOT(a): return (a[0], a[1] ^ 1)


def _exact_add_step(c, pa, tb, w_sum, info, _hit=None):
    """Exact bit-level minimal-carry ripple addition over exact reachable (a_i, b_i, c_i) sets (proof.md §4.2)."""
    out = []
    carry = (ZERO, 0)
    for b in range(w_sum):
        combos = info[b]
        a_bit = pa[b] if any(ai for ai, bi, ci in combos) else (ZERO, 0)
        b_bit = tb[b] if any(bi for ai, bi, ci in combos) else (ZERO, 0)
        c_bit = carry if any(ci for ai, bi, ci in combos) else (ZERO, 0)
        ab_can = any(ai and bi for ai, bi, ci in combos)
        ac_can = any(ai and ci for ai, bi, ci in combos)
        bc_can = any(bi and ci for ai, bi, ci in combos)
        need_cout = (b < w_sum - 1) and any((ai + bi + ci) >= 2 for ai, bi, ci in combos)

        def matches(fn):
            return all(fn(ai, bi, ci) == (1 if ai + bi + ci >= 2 else 0) for ai, bi, ci in combos)

        if c_bit == (ZERO, 0):
            if _hit: _hit("add_no_c")
            s = _lXOR(c, a_bit, b_bit)
            nc = _lAND(c, a_bit, b_bit) if (need_cout and ab_can) else (ZERO, 0)
        elif b_bit == (ZERO, 0):
            if _hit: _hit("add_no_b")
            s = _lXOR(c, a_bit, c_bit)
            nc = _lAND(c, a_bit, c_bit) if (need_cout and ac_can) else (ZERO, 0)
        elif not need_cout:
            if _hit: _hit("add_no_cout")
            s = _lXOR(c, _lXOR(c, a_bit, b_bit), c_bit)
            nc = (ZERO, 0)
        elif matches(lambda a, b, cc: cc):
            if _hit: _hit("add_cout_c")
            s = _lXOR(c, _lXOR(c, a_bit, b_bit), c_bit)
            nc = c_bit
        elif matches(lambda a, b, cc: (a & b) | cc):
            if _hit: _hit("add_cout_ab_or_c")
            t = _lXOR(c, b_bit, c_bit)
            s = _lXOR(c, a_bit, t)
            nc = _lOR(c, _lAND(c, a_bit, b_bit), c_bit)
        elif matches(lambda a, b, cc: (a ^ b) & cc):
            if _hit: _hit("add_cout_axb_c")
            t = _lXOR(c, a_bit, b_bit)
            s = _lXOR(c, t, c_bit)
            nc = _lAND(c, t, c_bit)
        elif matches(lambda a, b, cc: a & (b | cc)):
            if _hit: _hit("add_cout_a_boc")
            t = _lXOR(c, b_bit, c_bit)
            s = _lXOR(c, a_bit, t)
            nc = _lAND(c, a_bit, t if not bc_can else _lOR(c, b_bit, c_bit))
        elif matches(lambda a, b, cc: b & (a | cc)):
            if _hit: _hit("add_cout_b_aoc")
            t = _lXOR(c, a_bit, c_bit)
            s = _lXOR(c, b_bit, t)
            nc = _lAND(c, b_bit, t if not ac_can else _lOR(c, a_bit, c_bit))
        else:
            if _hit: _hit("add_full_adder")
            t = _lXOR(c, a_bit, b_bit)
            s = _lXOR(c, t, c_bit)
            nc = _lOR(c, _lAND(c, a_bit, b_bit), _lAND(c, t, c_bit))
        out.append(s)
        carry = nc
    return out


def analyze_adder_step(p, D, delta):
    """Exact bit-level reachability of S_{p-1} + term_p over all observable middle-layer prefixes (proof.md §4.2).

    For delta = 0 (m = 2*D + 1), observable inputs have total weight D.
    For delta = 1 (m = 2*D + 3), observable inputs have total weight in {D, D + 1}.
    """
    m = 2 * D + 1 + 2 * delta
    w_hi = D + delta
    k_lo = max(1, D - (m - p))
    k_hi = min(p - 1, w_hi)
    w0_vals = range(max(0, D - (m - p)), min(p - 1, w_hi) + 1)
    max_a0 = max((comb(p - 1, w) - 1 for w in w0_vals), default=0)
    pairs = [(max_a0, 0)]
    for k in range(k_lo, k_hi + 1):
        pairs.append((comb(p - 1, k - 1) - 1, comb(p - 1, k)))
    max_sum = max(am + bv for am, bv in pairs)
    w_sum = max_sum.bit_length() if max_sum > 0 else 0
    info = []
    for i in range(w_sum):
        mask = (1 << i) - 1
        combos = set()
        for am, bv in pairs:
            bi = (bv >> i) & 1
            blo = bv & mask
            thresh = (1 << i) - blo
            for ai in (0, 1):
                for ci in (0, 1):
                    if ci == 1 and blo == 0:
                        continue
                    alo_min = thresh if ci == 1 else 0
                    alo_max = mask if ci == 1 else (thresh - 1)
                    if alo_min <= alo_max and ((ai << i) | alo_min) <= am:
                        combos.add((ai, bi, ci))
        info.append(combos)
    return w_sum, info


def build_answer_plus(D, delta, _branch_counts=None):
    """Trie-shared exact-carry address circuit Answer_j of proof.md §4.2 for odd D >= 3, delta in {0, 1}.

    m = 2*D + 1 + 2*delta, r = (D - 1) // 2. Computes all V(m, r) m-bit read addresses addr(q_j XOR 1_E)
    with 0 standalone NOTs:
      - delta = 0: (1, rank_colex(y)) if |y| == D; else (0, phi(y)).
      - delta = 1: (1, rank_colex(y)) if |y| == D + 1; (1, C(m, D + 1) + rank_colex(y)) if |y| == D;
                   else (0, phi(y)).
    """
    assert D >= 3 and D % 2 == 1 and delta in (0, 1)
    m = 2 * D + 1 + 2 * delta
    r = (D - 1) // 2
    w_hi = D + delta
    c = Circuit()
    q_w = [c.input() for _ in range(m)]

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    base0 = [_lXOR(c, (q_w[p], 0), (q_w[m - 1], 1)) for p in range(m - 1)]

    eq_cache = {}

    def get_eq(p, A, k):
        if k < 0 or k > p:
            return (ZERO, 0)
        if p == 0:
            return (ONE, 0)
        if A & 1:
            A = ((1 << p) - 1) ^ A
            k = p - k
        key = (p, A, k)
        if key in eq_cache:
            return eq_cache[key]
        if p == 1:
            res = (q_w[0], 0) if k == 1 else (q_w[0], 1)
        else:
            flip = (A >> (p - 1)) & 1
            A_prev = A & ((1 << (p - 1)) - 1)
            yp = (q_w[p - 1], flip)
            if k == 0:
                res = _lAND(c, _lNOT(yp), get_eq(p - 1, A_prev, 0))
            elif k == p:
                res = _lAND(c, yp, get_eq(p - 1, A_prev, p - 1))
            elif p == 2 and k == 1:
                res = _lXOR(c, (q_w[0], 0), yp)
            else:
                res = _lOR(c, _lAND(c, yp, get_eq(p - 1, A_prev, k - 1)),
                           _lAND(c, _lNOT(yp), get_eq(p - 1, A_prev, k)))
        eq_cache[key] = res
        return res

    d1_cache = {}

    def get_d1_relaxed(p, A):
        """Exact relaxed (D + 1)-indicator: [|y[0..p-1]| == D + 1] OR [y[0..p-1] == 1_{0..D-1}] (proof.md §4.2)."""
        key = (p, A)
        if key in d1_cache:
            return d1_cache[key]
        A_prev = A & ((1 << (p - 1)) - 1)
        if p == D + 1:
            res = get_eq(D, A_prev, D)
        else:
            yp = (q_w[p - 1], (A >> (p - 1)) & 1)
            res = _lOR(c, _lAND(c, yp, get_eq(p - 1, A_prev, D)),
                       _lAND(c, _lNOT(yp), get_d1_relaxed(p - 1, A_prev)))
        d1_cache[key] = res
        return res

    adder_info = {p: analyze_adder_step(p, D, delta) for p in range(4, m + 1)}
    S_cache = {}

    def get_S(p, A):
        key = (p, A)
        if key in S_cache:
            return S_cache[key]
        if p == 3:
            y0 = (q_w[0], A & 1)
            y1 = (q_w[1], (A >> 1) & 1)
            y2 = (q_w[2], (A >> 2) & 1)
            b0 = _lAND(c, _lXOR(c, y0, y1), _lXOR(c, y1, y2))
            b1 = _lAND(c, _lNOT(y0), y2)
            S_cache[key] = [b0, b1]
            return S_cache[key]
        A_prev = A & ((1 << (p - 1)) - 1)
        prev_bits = get_S(p - 1, A_prev)
        flip = (A >> (p - 1)) & 1
        yp = (q_w[p - 1], flip)
        k_lo = max(1, D - (m - p))
        k_hi = min(p - 1, w_hi)
        w_sum, info = adder_info[p]
        if k_lo > k_hi:
            S_cache[key] = prev_bits
            return prev_bits
        inds = {k: _lAND(c, yp, get_eq(p - 1, A_prev, k - 1)) for k in range(k_lo, k_hi + 1)}
        max_term = max(comb(p - 1, k) for k in range(k_lo, k_hi + 1))
        w_term = max_term.bit_length()
        term = []
        for b in range(w_term):
            ks = [k for k in range(k_lo, k_hi + 1) if (comb(p - 1, k) >> b) & 1]
            if not ks:
                term.append((ZERO, 0))
            else:
                cur = inds[ks[0]]
                for k2 in ks[1:]:
                    cur = _lOR(c, cur, inds[k2])
                term.append(cur)
        pa = list(prev_bits) + [(ZERO, 0)] * (w_sum - len(prev_bits))
        tb = list(term) + [(ZERO, 0)] * (w_sum - len(term))
        out = _exact_add_step(c, pa, tb, w_sum, info, _hit=_hit)
        S_cache[key] = out
        return out

    Es = [sum(1 << idx for idx in comb_) for s_sz in range(r + 1) for comb_ in combinations(range(m), s_sz)]
    w_addr = m - 1
    out_wires = []

    if delta == 0:
        w_rank = (comb(m, D) - 1).bit_length()
        for E in Es:
            hi = get_eq(m, E, D)
            assert hi[1] == 0
            rk = get_S(m, E)
            rk = list(rk) + [(ZERO, 0)] * (w_addr - len(rk))
            flip_last = (E >> (m - 1)) & 1
            lo = []
            for p in range(w_addr):
                flip_p = (E >> p) & 1
                phi_p = (base0[p][0], base0[p][1] ^ flip_p ^ flip_last)
                if p >= w_rank or rk[p] == (ZERO, 0):
                    bit_p = _lAND(c, _lNOT(hi), phi_p, allow_neg_out=False)
                else:
                    d = _lXOR(c, rk[p], phi_p)
                    m1 = _lAND(c, hi, d)
                    bit_p = _lXOR(c, phi_p, m1, allow_neg_out=False)
                assert bit_p[1] == 0
                lo.append(bit_p[0])
            out_wires.extend(lo + [hi[0]])
    else:
        offset_D = comb(m, D + 1)
        max_rD = comb(m, D) - 1
        off_info = []
        for i in range(w_addr):
            mask = (1 << i) - 1
            combos = set()
            for ai in (0, 1):
                if (ai << i) <= offset_D - 1:
                    combos.add((ai, 0, 0))
            bi = (offset_D >> i) & 1
            blo = offset_D & mask
            thresh = (1 << i) - blo
            for ai in (0, 1):
                for ci in (0, 1):
                    if ci == 1 and blo == 0:
                        continue
                    alo_min = thresh if ci == 1 else 0
                    alo_max = mask if ci == 1 else (thresh - 1)
                    if alo_min <= alo_max and ((ai << i) | alo_min) <= max_rD:
                        combos.add((ai, bi, ci))
            off_info.append(combos)

        for E in Es:
            is_D = get_eq(m, E, D)
            is_D1 = get_d1_relaxed(m, E)
            is_mid = _lOR(c, is_D, is_D1, allow_neg_out=False)
            assert is_mid[1] == 0
            rk = get_S(m, E)
            pa = list(rk) + [(ZERO, 0)] * (w_addr - len(rk))
            tb = [is_D if ((offset_D >> i) & 1) else (ZERO, 0) for i in range(w_addr)]
            mid_lo = _exact_add_step(c, pa, tb, w_addr, off_info, _hit=_hit)
            flip_last = (E >> (m - 1)) & 1
            lo = []
            for p in range(w_addr):
                flip_p = (E >> p) & 1
                phi_p = (base0[p][0], base0[p][1] ^ flip_p ^ flip_last)
                if mid_lo[p] == (ZERO, 0):
                    bit_p = _lAND(c, _lNOT(is_mid), phi_p, allow_neg_out=False)
                else:
                    d = _lXOR(c, mid_lo[p], phi_p)
                    m1 = _lAND(c, is_mid, d)
                    bit_p = _lXOR(c, phi_p, m1, allow_neg_out=False)
                assert bit_p[1] == 0
                lo.append(bit_p[0])
            out_wires.extend(lo + [is_mid[0]])

    assert c.count_nots() == 0
    S_cache.clear(); eq_cache.clear(); d1_cache.clear()
    c.memo.clear()
    return c, q_w, Es, out_wires


_A_CACHE = {}


def A_plus(D, delta):
    """Exact procedure-defined Answer_j gate count for odd D >= 3, delta in {0, 1}."""
    key = (D, delta)
    if key not in _A_CACHE:
        c, _, _, outs = build_answer_plus(D, delta)
        _A_CACHE[key] = c.size(outs)
        del c, outs
        gc.collect()
    return _A_CACHE[key]


# ----------------------------------------------------------------------------- Query & Reconstruct (§4.3, §4.4)
def build_query(D, delta, _branch_counts=None):
    """Query circuit for m = 2*D + 1 + 2*delta, odd D >= 3: unrank D-subset S via build_unrank(m, D),
    then q_2 = z XOR 1_S in m gates (absorbing any trailing NOT into XNOR, 0 standalone NOTs)."""
    assert D >= 3 and D % 2 == 1 and delta in (0, 1)
    m = 2 * D + 1 + 2 * delta
    s_bits = (comb(m, D) - 1).bit_length()
    c = Circuit()
    s_w = [c.input() for _ in range(s_bits)]
    z_w = [c.input() for _ in range(m)]
    v_w = build_unrank(c, s_w, m, D, _branch_counts=_branch_counts)
    q2_w = []
    v_lits = []
    for p in range(m):
        vp = v_w[p]
        if vp >= 0 and c.op[vp] == 16:
            u = c.arg0[vp]
            v_lits.append((u, 1))
            q2_w.append(c.gate(0b1001, z_w[p], u))
        else:
            v_lits.append((vp, 0))
            q2_w.append(c.XOR(z_w[p], vp))
    return c, s_w, z_w, v_lits, q2_w


_Q_CACHE = {}


def Q_plus(D, delta):
    """Exact procedure-defined Query gate count for odd D >= 3, delta in {0, 1}."""
    key = (D, delta)
    if key not in _Q_CACHE:
        c, _, _, v_lits, q2_w = build_query(D, delta)
        roots = [w for w, _ in v_lits if w >= 0] + q2_w
        assert sum(1 for v in _reachable(c, roots) if c.op[v] == 16) == 0
        _Q_CACHE[key] = c.size(roots)
    return _Q_CACHE[key]


def _reachable(c, outputs):
    op, a0, a1 = c.op, c.arg0, c.arg1
    seen, st = set(), [o for o in outputs if o >= 0]
    while st:
        v = st.pop()
        if v in seen:
            continue
        seen.add(v)
        k = op[v]
        if 1 <= k <= 15:
            if a0[v] >= 0: st.append(a0[v])
            if a1[v] >= 0: st.append(a1[v])
        elif k == 16:
            st.append(a0[v])
    return seen


def Pyr_plus(D, delta):
    """Exact closed-form gate count of build_threshold_pyramid_plus(D, delta) for m = 2*D + 1 + 2*delta (§4.4)."""
    m = 2 * D + 1 + 2 * delta
    r = (D - 1) // 2
    dp = 14 * r * r + (16 + 12 * delta) * r + (2 + 2 * delta)
    pyr = 2 * sum(
        comb(p, s - 1) * (2 * min(r - s, m - 1 - p) + 1)
        for s in range(1, r + 1)
        for p in range(s - 1, m)
    )
    return dp + pyr


def build_threshold_pyramid_plus(c, q_w, D, delta):
    """Pruned 1-bit DP + monotone 2-gate pyramid computing g_E = [|q XOR 1_E| >= D] for all |E| <= r (§4.4)."""
    m = 2 * D + 1 + 2 * delta
    r = (D - 1) // 2
    t_lo, t_hi = D - r, D + r
    dp = {0: ONE}
    for i in range(1, m + 1):
        b = q_w[i - 1]
        rem = m - i
        lo_k = max(1, t_lo - rem)
        hi_k = min(i, t_hi)
        new_dp = {0: ONE}
        for k in range(lo_k, hi_k + 1):
            stay = dp.get(k, ZERO)
            prev = dp.get(k - 1, ZERO)
            new_dp[k] = c.OR(stay, c.AND(b, prev))
        dp = new_dp
    F = {((), t): dp[t] for t in range(t_lo, t_hi + 1)}
    g_out = {(): F[((), D)]}
    for s in range(1, r + 1):
        for E in combinations(range(m), s):
            Ep, p = E[:-1], E[-1]
            qp = q_w[p]
            rad = min(r - s, m - 1 - p)
            for t in range(D - rad, D + rad + 1):
                F[(E, t)] = c.OR(F[(Ep, t + 1)], c.gate(0b0010, qp, F[(Ep, t - 1)]))
            g_out[E] = F[(E, D)]
    return g_out


def GR_formula(D, delta, w_len=W):
    """Exact closed-form G_R of proof.md §0, §4.4 for m = 2*D + 1 + 2*delta, odd D >= 3, delta in {0, 1}."""
    m = 2 * D + 1 + 2 * delta
    r = (D - 1) // 2
    v_cnt = V(m, r)
    pi_g = sum(comb(m, s) for s in range(2, r + 1))
    return pi_g + 2 * Pyr_plus(D, delta) + 2 * (v_cnt - 1) + w_len * (4 * v_cnt - 1) + 3 * (w_len - 1)


def build_reconstruct(c, v_lits, q1_w, q2_w, a1_blocks, a2_blocks, c_w, D, delta):
    """Full client Reconstruct circuit for m = 2*D + 1 + 2*delta, odd D >= 3, delta in {0, 1} (0 standalone NOTs)."""
    m = 2 * D + 1 + 2 * delta
    r = (D - 1) // 2
    w_len = len(a1_blocks[0])
    pi = {(): (ONE, 0)}
    for p in range(m):
        pi[(p,)] = v_lits[p]
    for s_sz in range(2, r + 1):
        for E in combinations(range(m), s_sz):
            pi[E] = _lAND(c, pi[E[:-1]], v_lits[E[-1]], allow_neg_out=False)
    g1 = build_threshold_pyramid_plus(c, q1_w, D, delta)
    g2 = build_threshold_pyramid_plus(c, q2_w, D, delta)
    Es = [E for s_sz in range(r + 1) for E in combinations(range(m), s_sz)]
    out_blk = []
    for bit_i in range(w_len):
        acc = c.XOR(c.AND(g1[()], a1_blocks[0][bit_i]), c.AND(g2[()], a2_blocks[0][bit_i]))
        for idx in range(1, len(Es)):
            E = Es[idx]
            m1_e = _lAND(c, pi[E], (g1[E], 0), allow_neg_out=False)[0]
            m2_e = _lAND(c, pi[E], (g2[E], 0), allow_neg_out=False)[0]
            term = c.XOR(c.AND(m1_e, a1_blocks[idx][bit_i]), c.AND(m2_e, a2_blocks[idx][bit_i]))
            acc = c.XOR(acc, term)
        out_blk.append(acc)
    cur = list(out_blk)
    for sel in c_w:
        nxt = []
        for i in range(0, len(cur), 2):
            lo, hi = cur[i], cur[i + 1]
            nxt.append(c.XOR(lo, c.AND(sel, c.XOR(lo, hi))))
        cur = nxt
    assert len(cur) == 1
    return cur[0]


def build_preprocess_1bit(D, delta):
    """Exact 1-bit truncated Mobius transform preprocessing circuit for m = 2*D + 1 + 2*delta (odd D >= 3, delta in {0, 1}).
    Returns (c, x_wires, T_half, T_mid) where T_half has 2^(m - 1) wires (|y| >= D + 1 + delta at phi(y))
    and T_mid has C(m, D) wires (delta = 0) or C(m, D + 1) + C(m, D) wires (delta = 1)."""
    m = 2 * D + 1 + 2 * delta
    d_masks = sorted(
        (sum(1 << p for p in S) for S in combinations(range(m), D)),
        key=lambda mask: tuple(reversed([p for p in range(m) if (mask >> p) & 1]))
    )
    c = Circuit()
    x_w = [c.input() for _ in range(len(d_masks))]
    A = {mask: x_w[idx] for idx, mask in enumerate(d_masks)}
    for i in range(m):
        bit = 1 << i
        new_A = dict(A)
        for y in range(1 << m):
            if not (y & bit) or y.bit_count() <= D:
                continue
            lo = A.get(y ^ bit)
            hi = A.get(y)
            if lo is None:
                continue
            new_A[y] = lo if hi is None else c.XOR(hi, lo)
        A = new_A
    T_half = [None] * (1 << (m - 1))
    for y in range(1 << m):
        if y.bit_count() >= D + 1 + delta:
            yb = [(y >> p) & 1 for p in range(m)]
            phi = sum((1 - (yb[p] ^ yb[m - 1])) << p for p in range(m - 1))
            T_half[phi] = A[y]
    assert all(w is not None for w in T_half)
    if delta == 0:
        T_mid = list(x_w)
    else:
        d1_masks = sorted(
            (sum(1 << p for p in S) for S in combinations(range(m), D + 1)),
            key=lambda mask: tuple(reversed([p for p in range(m) if (mask >> p) & 1]))
        )
        T_mid = [A[mk] for mk in d1_masks] + list(x_w)
    return c, x_w, T_half, T_mid, A


# ----------------------------------------------------------------------------- bit-sliced helpers & tests (§8.5)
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
    op, a0, a1 = c.op, c.arg0, c.arg1
    for i in range(len(op)):
        k = op[i]
        if 1 <= k <= 15:
            val[i] = _slice(k, val[a0[i]], val[a1[i]], mask)
        elif k == 16:
            val[i] = (~val[a0[i]]) & mask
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


UNRANK_SMALL_CASES = [
    (6, 3), (7, 3), (8, 3), (9, 3), (9, 4), (10, 4), (10, 5),
    (11, 5), (12, 6), (13, 5), (13, 6), (14, 7), (15, 3),
]
# Headline direct sum at n = 10^10: 3 * m19D9 + 22 * m13D5 (S = 3.9969n <= 4.0n, W = 566,777,274)
PARAMS = [(9, 0), (5, 1)]


def check_unrank_invariant(m, k):
    """Mechanically verify the whole-range simulation invariant (I1)-(I3) of proof.md §4.3
    on EVERY valid rank s in [0, C(m, k)) and EVERY step p = m - 1 .. 0 of build_unrank(m, k)."""
    cap = comb(m, k)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    outs = build_unrank(c, s_wires, m, k, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    op, a0, a1 = c.op, c.arg0, c.arg1
    for idx_n in range(len(op)):
        k_op = op[idx_n]
        if 1 <= k_op <= 15:
            val[idx_n] = _slice(k_op, val[a0[idx_n]], val[a1[idx_n]], mk)
        elif k_op == 16:
            val[idx_n] = (~val[a0[idx_n]]) & mk
    subs = colex_subsets(m, k)
    assert len(subs) == cap
    want_mem = [0] * m
    for rk, S in enumerate(subs):
        bit = 1 << rk
        for elem in S:
            want_mem[elem] |= bit
    got_mem = [val[o] for o in outs]
    assert got_mem == want_mem, ("FUNC-MEM", m, k)

    cur_t = [k] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                assert got == (1 if ts == tf else 0), ("I1", m, k, rk, p, tf, ts, got)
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


def _check_restricted_odc(c, outputs, idx_wires, n_vecs, check_global=False):
    """Exact bit-sliced ODC check over all n_vecs inputs ({0, 1, a, ~a, b, ~b}; plus global wires if requested)."""
    mask = (1 << n_vecs) - 1
    cols = {}
    for bi, w in enumerate(idx_wires):
        half = 1 << bi
        blk = ((1 << half) - 1) << half
        step = half << 1
        cols[w] = _rep_bits(blk, step, (n_vecs + step - 1) // step) & mask
    base = _eval_all_sliced(c, cols, n_vecs)
    op, a0, a1 = c.op, c.arg0, c.arg1
    n_nodes = len(op)
    fanout = [[] for _ in range(n_nodes)]
    for i in range(n_nodes):
        if 1 <= op[i] <= 15:
            fanout[a0[i]].append(i)
            fanout[a1[i]].append(i)
    out_set = set(outputs)
    gates = [i for i in range(n_nodes) if 1 <= op[i] <= 15]
    assert c.count_nots() == 0
    for g_id in gates:
        cone_set = set()
        st = list(fanout[g_id])
        while st:
            u = st.pop()
            if u not in cone_set:
                cone_set.add(u)
                st.extend(fanout[u])
        cone = sorted(cone_set)
        v2 = {g_id: (~base[g_id]) & mask}
        for j in cone:
            va = v2.get(a0[j], base[a0[j]])
            vb = v2.get(a1[j], base[a1[j]])
            v2[j] = _slice(op[j], va, vb, mask)
        obs = 0
        for o in cone:
            if o in out_set:
                obs |= base[o] ^ v2[o]
        if g_id in out_set:
            obs |= mask
        assert obs != 0, f"dead gate {g_id}"
        gv = base[g_id] & obs
        assert gv != 0 and gv != obs, f"const-replaceable gate {g_id}"
        for cand in (a0[g_id], a1[g_id]):
            cv = base[cand] & obs
            assert cv != gv and ((~base[cand]) & obs) != gv, f"own-input-replaceable gate {g_id}"
        if check_global:
            for w in range(n_nodes):
                if w == g_id or w in cone_set:
                    continue
                cv = base[w] & obs
                assert cv != gv and ((~base[w]) & obs) != gv, f"global-replaceable gate {g_id} by {w}"
    return len(gates)


def _expected_addr(y, m, D, delta):
    wt = y.bit_count()
    if delta == 0 and wt == D:
        ones = [i for i in range(m) if (y >> i) & 1]
        return (1 << (m - 1)) | sum(comb(pos, j + 1) for j, pos in enumerate(ones))
    if delta == 1 and wt == D + 1:
        ones = [i for i in range(m) if (y >> i) & 1]
        return (1 << (m - 1)) | sum(comb(pos, j + 1) for j, pos in enumerate(ones))
    if delta == 1 and wt == D:
        ones = [i for i in range(m) if (y >> i) & 1]
        return (1 << (m - 1)) | (comb(m, D + 1) + sum(comb(pos, j + 1) for j, pos in enumerate(ones)))
    yb = [(y >> i) & 1 for i in range(m)]
    return sum((1 - (yb[i] ^ yb[m - 1])) << i for i in range(m - 1))


def verify_answer_plus_small(D, delta, check_odc=True):
    """Exhaustive functional, distinct-address, zero-NOT, and restricted-ODC check of build_answer_plus(D, delta)."""
    m = 2 * D + 1 + 2 * delta
    c, q_w, Es, outs = build_answer_plus(D, delta)
    M = 1 << m
    cols = {}
    for bi, w in enumerate(q_w):
        half = 1 << bi
        blk = ((1 << half) - 1) << half
        cols[w] = _rep_bits(blk, half << 1, M // (half << 1))
    val = _eval_all_sliced(c, cols, M)
    for q in range(M):
        addrs = set()
        for idx, E in enumerate(Es):
            y = q ^ E
            chunk = outs[idx * m : (idx + 1) * m]
            addr = sum((((val[chunk[b]] >> q) & 1) << b) for b in range(m))
            exp = _expected_addr(y, m, D, delta)
            assert addr == exp, (D, delta, q, E, addr, exp)
            addrs.add(addr)
        assert len(addrs) == len(Es)
    checked = M * len(Es)
    if check_odc:
        checked += _check_restricted_odc(c, outs, q_w, M, check_global=False)
    return checked


def verify_preprocess_unique_supports(D, delta):
    """Verify Mobius preprocessing gate count Z_plus(D, delta), exact output, and strict wire-support uniqueness."""
    m = 2 * D + 1 + 2 * delta
    c, x_w, T_half, T_mid, A = build_preprocess_1bit(D, delta)
    want_z = Z_plus(D, delta)
    outs = T_half + (T_mid[:comb(m, D + 1)] if delta == 1 else [])
    assert c.size(outs) == want_z and len(c.op) - len(x_w) == want_z
    d_masks = sorted(
        (sum(1 << p for p in S) for S in combinations(range(m), D)),
        key=lambda mask: tuple(reversed([p for p in range(m) if (mask >> p) & 1]))
    )
    sup = {x_w[idx]: (1 << idx) for idx in range(len(x_w))}
    seen = set(sup.values())
    for i in range(len(c.op)):
        if 1 <= c.op[i] <= 15:
            assert c.op[i] == 0b0110
            sa, sb = sup[c.arg0[i]], sup[c.arg1[i]]
            assert (sa & sb) == 0
            s_out = sa ^ sb
            assert s_out not in seen
            seen.add(s_out)
            sup[i] = s_out
    for y in range(1 << m):
        if y.bit_count() >= D + 1:
            want = sum((1 << idx) for idx, mk in enumerate(d_masks) if (mk & y) == mk)
            assert sup[A[y]] == want
            if y.bit_count() >= D + 1 + delta:
                yb = [(y >> p) & 1 for p in range(m)]
                phi = sum((1 - (yb[p] ^ yb[m - 1])) << p for p in range(m - 1))
                assert T_half[phi] == A[y]
    return len(seen)


def verify_query_exhaustive(D, delta, all_coins=True):
    """Exhaustively evaluate complete build_query(D, delta) on ALL C(m, D) ranks (and ALL 2^m coins if all_coins)."""
    m = 2 * D + 1 + 2 * delta
    N = comb(m, D)
    cq, sq, zq, v_lits, q2q = build_query(D, delta)
    subs = colex_subsets(m, D)
    sub_masks = [sum(1 << p for p in S) for S in subs]
    if all_coins:
        M = 1 << m
        total = N * M
        ones_M = (1 << M) - 1
        cols = {}
        for bi, w in enumerate(sq):
            col = 0
            for rk in range(N):
                if (rk >> bi) & 1:
                    col |= ones_M << (rk * M)
            cols[w] = col
        for bi, w in enumerate(zq):
            half = 1 << bi
            blk = ((1 << half) - 1) << half
            one_z = _rep_bits(blk, half << 1, M // (half << 1))
            cols[w] = _rep_bits(one_z, M, N)
    else:
        coins = [0, (1 << m) - 1, 0x1555 & ((1 << m) - 1), 0x0AAA & ((1 << m) - 1)]
        M = len(coins)
        total = N * M
        ones_M = (1 << M) - 1
        cols = {}
        for bi, w in enumerate(sq):
            col = 0
            for rk in range(N):
                if (rk >> bi) & 1:
                    col |= ones_M << (rk * M)
            cols[w] = col
        for bi, w in enumerate(zq):
            one_z = sum(((coins[ci] >> bi) & 1) << ci for ci in range(M))
            cols[w] = _rep_bits(one_z, M, N)
    val = _eval_all_sliced(cq, cols, total)
    mk = (1 << total) - 1
    for p in range(m):
        vw, vneg = v_lits[p]
        got_v = val[vw] ^ (mk if vneg else 0)
        want_v = 0
        for rk in range(N):
            if (sub_masks[rk] >> p) & 1:
                want_v |= ones_M << (rk * M)
        assert got_v == want_v, ("QUERY-V", D, delta, p)
        assert val[q2q[p]] == (cols[zq[p]] ^ want_v), ("QUERY-Q2", D, delta, p)
    roots = [w for w, _ in v_lits if w >= 0] + q2q
    assert sum(1 for v in _reachable(cq, roots) if cq.op[v] == 16) == 0
    return total


def verify_reconstruct_composed_odc_D3(delta):
    """Verify 0 dead, 0 const, 0 own-input, and 0 global non-descendant wire replacements on build_reconstruct(3, delta, w=2)
    under the EXACT composed honest distribution (Prep + Query + Answer -> Reconstruct)."""
    import random as _random
    D = 3; m = 2 * D + 1 + 2 * delta; r = 1; w_len = 2; N = comb(m, D)
    Es = [E for s_sz in range(r + 1) for E in combinations(range(m), s_sz)]
    E_masks = [sum(1 << p for p in E) for E in Es]
    monoms = [sum(1 << p for p in S) for S in colex_subsets(m, D)]
    cr = Circuit()
    v_r = [(cr.input(), 0) for _ in range(m)]
    q1_r = [cr.input() for _ in range(m)]
    q2_r = [cr.input() for _ in range(m)]
    a1_r = [[cr.input() for _ in range(w_len)] for _ in range(len(Es))]
    a2_r = [[cr.input() for _ in range(w_len)] for _ in range(len(Es))]
    c_r = [cr.input()]
    out_r = build_reconstruct(cr, v_r, q1_r, q2_r, a1_r, a2_r, c_r, D, delta)
    assert cr.size([out_r]) == GR_formula(D, delta, w_len=w_len)
    assert cr.count_nots() == 0

    def _honest_vec(S_mask, q1, db_planes, off):
        q2 = q1 ^ S_mask
        a1_vals, a2_vals = [], []
        for em in E_masks:
            for q, av in ((q1, a1_vals), (q2, a2_vals)):
                y = q ^ em
                y_eff = y if y.bit_count() >= D else (y ^ ((1 << m) - 1))
                for b in range(w_len):
                    dp = db_planes[b]
                    v = 0
                    while dp:
                        lsb = dp & -dp
                        if (monoms[lsb.bit_length() - 1] & y_eff) == monoms[lsb.bit_length() - 1]:
                            v ^= 1
                        dp ^= lsb
                    av.append(v)
        return ([(S_mask >> p) & 1 for p in range(m)]
                + [(q1 >> p) & 1 for p in range(m)]
                + [(q2 >> p) & 1 for p in range(m)]
                + a1_vals + a2_vals + [off])

    samples = []
    for em in E_masks:
        s_idx = next(k for k, sm in enumerate(monoms) if (sm & em) == em)
        S_mask = monoms[s_idx]
        for q1 in (S_mask ^ em, em):
            for b in range(w_len):
                samples.append(_honest_vec(S_mask, q1, [0] * w_len, b))
                dp = [0] * w_len
                dp[b] = 1 << s_idx
                samples.append(_honest_vec(S_mask, q1, dp, b))
    rng = _random.Random(20261231)
    for q in range(1 << m):
        for _ in range(3):
            s_idx = rng.randrange(N)
            S_mask = monoms[s_idx]
            dp = [rng.randrange(1 << N) for _ in range(w_len)]
            samples.append(_honest_vec(S_mask, q, dp, rng.randrange(w_len)))
            samples.append(_honest_vec(S_mask, q ^ S_mask, dp, rng.randrange(w_len)))

    n_s = len(samples)
    mk = (1 << n_s) - 1
    cols = {}
    for idx_in, w in enumerate(cr.inputs):
        col = 0
        for si, vec in enumerate(samples):
            if vec[idx_in]:
                col |= (1 << si)
        cols[w] = col
    base = _eval_all_sliced(cr, cols, n_s)
    op_r, a0_r, a1_r_a = cr.op, cr.arg0, cr.arg1
    n_nodes = len(op_r)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        if 1 <= op_r[i] <= 15:
            for u in (a0_r[i], a1_r_a[i]):
                desc[u].add(i)
                desc[u].update(desc[i])
    gates = [i for i in range(n_nodes) if 1 <= op_r[i] <= 15]
    for g_id in gates:
        cone = sorted(desc[g_id])
        v2 = {g_id: (~base[g_id]) & mk}
        for j in cone:
            v2[j] = _slice(op_r[j], v2.get(a0_r[j], base[a0_r[j]]), v2.get(a1_r_a[j], base[a1_r_a[j]]), mk)
        obs = (base[out_r] ^ v2[out_r]) if g_id != out_r else mk
        assert obs != 0, ("RECON-DEAD", delta, g_id)
        gv = base[g_id] & obs
        assert gv != 0 and gv != obs, ("RECON-CONST", delta, g_id)
        for w in range(n_nodes):
            if w == g_id or w in desc[g_id]:
                continue
            cv = base[w] & obs
            assert cv != gv and ((~base[w]) & obs) != gv, ("RECON-GLOB", delta, g_id, w)
    return len(gates) * n_s


def verify_e2e_pir_D3(delta):
    """End-to-end 2-server PIR verification for D = 3, delta in {0, 1} (w_len = 2) on ALL C(m, 3) * 2^m * 2
    executions using actual Preprocess/Query/Answer/Reconstruct circuits."""
    D = 3; m = 2 * D + 1 + 2 * delta; r = 1; w_len = 2
    N = comb(m, D); M = 1 << m; half_sz = 1 << (m - 1)
    cp, xp, T_half, T_mid, _ = build_preprocess_1bit(D, delta)
    cq, sq, zq, v_lits, q2q = build_query(D, delta)
    ca, qa, Es, outs_a = build_answer_plus(D, delta)
    cr = Circuit()
    v_r = [(cr.input(), 0) for _ in range(m)]
    q1_r = [cr.input() for _ in range(m)]
    q2_r = [cr.input() for _ in range(m)]
    a1_r = [[cr.input() for _ in range(w_len)] for _ in range(len(Es))]
    a2_r = [[cr.input() for _ in range(w_len)] for _ in range(len(Es))]
    c_r = [cr.input()]
    out_r = build_reconstruct(cr, v_r, q1_r, q2_r, a1_r, a2_r, c_r, D, delta)
    assert cr.size([out_r]) == GR_formula(D, delta, w_len=w_len)
    assert cr.count_nots() == 0

    cols_a = {}
    for bi, w in enumerate(qa):
        half = 1 << bi
        blk = ((1 << half) - 1) << half
        cols_a[w] = _rep_bits(blk, half << 1, M // (half << 1))
    val_a = _eval_all_sliced(ca, cols_a, M)
    ans_idx = []
    for q in range(M):
        row = []
        for idx in range(len(Es)):
            ad = sum(((val_a[outs_a[idx * m + j]] >> q) & 1) << j for j in range(m))
            row.append((ad & (half_sz - 1)) if (ad >> (m - 1)) == 0 else (half_sz + (ad & (half_sz - 1))))
        ans_idx.append(row)

    total = N * M
    cols_q = {}
    ones_M = (1 << M) - 1
    for bi, w in enumerate(sq):
        col = 0
        for rk in range(N):
            if (rk >> bi) & 1:
                col |= ones_M << (rk * M)
        cols_q[w] = col
    for bi, w in enumerate(zq):
        half = 1 << bi
        blk = ((1 << half) - 1) << half
        one_z = _rep_bits(blk, half << 1, M // (half << 1))
        cols_q[w] = _rep_bits(one_z, M, N)
    val_q = _eval_all_sliced(cq, cols_q, total)
    mk_tot = (1 << total) - 1
    v_cols = [val_q[w] ^ (mk_tot if ng else 0) for w, ng in v_lits]
    q1_cols = [cols_q[w] for w in zq]
    q2_cols = [val_q[w] for w in q2q]
    q2_vals = [sum(((q2_cols[j] >> t) & 1) << j for j in range(m)) for t in range(total)]

    db = [[((s * 37 + b * 13 + (s ^ b)) >> 1) & 1 for b in range(w_len)] for s in range(N)]
    tbl = []
    for b in range(w_len):
        plane_x = [db[s][b] for s in range(N)]
        tbl.append(cp.evaluate(plane_x, T_half) + cp.evaluate(plane_x, T_mid))

    cols_r = {}
    for p in range(m):
        cols_r[v_r[p][0]] = v_cols[p]
        cols_r[q1_r[p]] = q1_cols[p]
        cols_r[q2_r[p]] = q2_cols[p]
    for idx in range(len(Es)):
        for b in range(w_len):
            col1 = 0
            col2 = 0
            tb = tbl[b]
            for t in range(total):
                z_val = t & (M - 1)
                if tb[ans_idx[z_val][idx]]:
                    col1 |= (1 << t)
                if tb[ans_idx[q2_vals[t]][idx]]:
                    col2 |= (1 << t)
            cols_r[a1_r[idx][b]] = col1
            cols_r[a2_r[idx][b]] = col2
    checked = 0
    for off in range(w_len):
        cols_r[c_r[0]] = mk_tot if off else 0
        got_col = _eval_sliced(cr, cols_r, [out_r], total)[0]
        want_col = 0
        for rk in range(N):
            if db[rk][off]:
                want_col |= ones_M << (rk * M)
        assert got_col == want_col, ("E2E-D3", delta, off)
        checked += total
    return checked


def branch_coverage_report(per_par_precomputed=None):
    per_exh, per_cases = {}, {}
    for m, k in UNRANK_SMALL_CASES:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, k) - 1).bit_length()))]
        build_unrank(c, sw, m, k, _branch_counts=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((m, k), cnt))
    for D, delta in ((3, 0), (5, 0), (3, 1), (5, 1)):
        bc = {}
        build_answer_plus(D, delta, _branch_counts=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append((("ans", D, delta), cnt))
    if per_par_precomputed is not None:
        per_par = per_par_precomputed
    else:
        per_par = {}
        for D, delta in PARAMS:
            bc = {}
            build_query(D, delta, _branch_counts=bc)
            c, _, _, _ = build_answer_plus(D, delta, _branch_counts=bc)
            del c
            gc.collect()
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


def small_case_test():
    checked = 0
    # 1. Exhaustive (I1)-(I3) invariant + colex membership checks on build_unrank (incl. (9,3) and production (13,5)!)
    for m, k in UNRANK_SMALL_CASES:
        checked += check_unrank_invariant(m, k)
    # 2. Exhaustive complete Query checks on (3,0), (3,1), (5,0) [all (s, z)] + production (5,1) [all 1,287 ranks x 4 coins]
    checked += verify_query_exhaustive(3, 0, all_coins=True)
    checked += verify_query_exhaustive(3, 1, all_coins=True)
    checked += verify_query_exhaustive(5, 0, all_coins=True)
    checked += verify_query_exhaustive(5, 1, all_coins=False)
    # 3. Exhaustive functional + distinct-address + restricted-ODC on Answer_plus for (3,0), (5,0), (3,1), AND production (5,1)!
    checked += verify_answer_plus_small(3, 0, check_odc=True)
    checked += verify_answer_plus_small(5, 0, check_odc=True)
    checked += verify_answer_plus_small(3, 1, check_odc=True)
    checked += verify_answer_plus_small(5, 1, check_odc=True)
    gc.collect()
    # 4. Exhaustive Pyramid exact gate count + ODC checks on (3,0), (3,1) [global] and (5,0), production (5,1) [restricted]
    for D, delta, glob in ((3, 0, True), (3, 1, True), (5, 0, False), (5, 1, False)):
        m = 2 * D + 1 + 2 * delta; r = (D - 1) // 2
        cp = Circuit(); qw = [cp.input() for _ in range(m)]
        g_out = build_threshold_pyramid_plus(cp, qw, D, delta)
        outs = [g_out[E] for s in range(r + 1) for E in combinations(range(m), s)]
        assert cp.size(outs) == Pyr_plus(D, delta)
        checked += _check_restricted_odc(cp, outs, qw, 1 << m, check_global=glob)
    # 5. Exact Mobius preprocessing gate count & strict wire-support uniqueness on (3,0), (5,0), (3,1), and production (5,1)
    for D, delta in ((3, 0), (5, 0), (3, 1), (5, 1)):
        checked += verify_preprocess_unique_supports(D, delta)
    # 6. Exhaustive end-to-end PIR correctness on (3,0) [8,960 execs] and (3,1) [86,016 execs]
    checked += verify_e2e_pir_D3(0)
    checked += verify_e2e_pir_D3(1)
    # 7. Exact composed honest-distribution global ODC check on Reconstruct(3, delta, w=2) for delta in {0, 1}
    checked += verify_reconstruct_composed_odc_D3(0)
    checked += verify_reconstruct_composed_odc_D3(1)
    gc.collect()
    # 8. Single-pass functional + branch-coverage build of PARAMS = [(9, 0), (5, 1)]
    per_par = {}
    for D, delta in PARAMS:
        m = 2 * D + 1 + 2 * delta
        bc = {}
        cq, _, _, v_lits, q2_w = build_query(D, delta, _branch_counts=bc)
        roots = [w for w, _ in v_lits if w >= 0] + q2_w
        assert sum(1 for v in _reachable(cq, roots) if cq.op[v] == 16) == 0
        _Q_CACHE[(D, delta)] = cq.size(roots)
        assert _Q_CACHE[(D, delta)] > 0
        del cq, v_lits, q2_w, roots
        c, qw, Es, outs = build_answer_plus(D, delta, _branch_counts=bc)
        _A_CACHE[(D, delta)] = c.size(outs)
        assert _A_CACHE[(D, delta)] > 0
        for q_val in (0, (1 << D) - 1, (1 << (D + 1)) - 1, (1 << m) - 1, 0x55555 & ((1 << m) - 1)):
            qbits = [(q_val >> i) & 1 for i in range(m)]
            res = c.evaluate(qbits, outs)
            addrs = set()
            for idx, E in enumerate(Es):
                y = q_val ^ E
                ad = sum(res[idx * m + b] << b for b in range(m))
                exp = _expected_addr(y, m, D, delta)
                assert ad == exp
                addrs.add(ad)
            assert len(addrs) == len(Es)
            checked += len(Es)
        del c, qw, Es, outs
        gc.collect()
        for name, cnt in bc.items():
            per_par[name] = per_par.get(name, 0) + cnt
    return checked, per_par


# ----------------------------------------------------------------------------- cost theorem (§5)
def point(D, delta, w=W):
    if D < 5 or D % 2 == 0 or delta not in (0, 1):
        raise ValueError("needs odd integer D >= 5 and delta in {0, 1}")
    m = 2 * D + 1 + 2 * delta
    r = (D - 1) // 2
    v_cnt = V(m, r)
    n0 = w * comb(m, D)
    s_bits = w * M_plus(D, delta)
    ga = A_plus(D, delta)
    gp = w * Z_plus(D, delta)
    server = dict(
        S=s_bits,
        R=v_cnt,
        B=v_cnt,
        U=w * v_cnt,
        GA=ga,
        GP=gp,
        Cq=m,
        Ca=w * v_cnt,
    )
    return dict(
        id=f"m{m}D{D}",
        family="finite-differences",
        variant="fd-halfspace-plus",
        params=dict(m=m, D=D, delta=delta),
        source_stated=True,
        n0=n0,
        servers=[dict(server), dict(server)],
        GQ=Q_plus(D, delta),
        GR=GR_formula(D, delta, w),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(D, delta, w) for D, delta in PARAMS]


def nominations():
    return [{"n": "10000000000", "x": "m19D9", "a": "3", "y": "m13D5", "b": "22"}]


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            Wv = W * s["R"] + s["GA"]
            print(p["id"], "n0=%d" % p["n0"], "W=%d" % Wv, "S=%d" % s["S"],
                  "C=%d" % (s["Cq"] + s["Ca"]), "L=%d" % (p["GQ"] + p["GR"]),
                  "P=%d" % (s["S"] + s["GP"]))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked, per_par = small_case_test()
        rows = branch_coverage_report(per_par_precomputed=per_par)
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
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": nominations()}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
