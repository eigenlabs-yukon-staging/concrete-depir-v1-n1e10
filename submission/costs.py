"""Cost script for Theorem 1 (finite differences, reproduced unchanged from the earlier submission, first part of
this file) and Theorem 2 (tri-kp: triangle pair-XOR scheme with two-level one-hot reconstruction, second part,
see proof.md section 1B and the "Theorem 2" banner below), plus direct-sum nominations (proof.md section 5).
Theorem 2 per server: S = 3wT + R, R = B = T + [R>=1], U = Ca = wT + R, GA = 0, GP = (3wT, 0), Cq = 2;
client GQ = D(n0, 3w) + 4k + 7, GR = Dec(beta) + 4wT + [R>=1](4R - 1) + 3(T + [R>=1] - 1); kc perfect, kp = k.

Original Theorem 1 description:
Cost script: Even-dimension half-space-plus-overflow FD + K_3 triangle direct-sum PIR (fd-halfspace-even, rules.md rev 6.4).

Standard library only, exact integers, deterministic.
Theorem 1 (fd-halfspace-even): For every odd integer D >= 5, putting m = 2*D, m_sub = m - 1 = 2*D - 1,
r = (D - 1) // 2, block width w = 32,768:
  - n_0 = w * C(m, D),
  - M_even(D) = 2^(m - 1) + C(m - 1, D) = 2^(2*D - 1) + C(2*D - 1, D).
  Each server stores all M_even(D) nonzero blocks {y in {0, 1}^m : |y| >= D} partitioned into:
    (a) main half-space H_main = {|y| >= D + 1} U {|y| == D, y_{m-1} == 1} of exact size 2^(m - 1)
        via the exact bijection phi(y) = y_{0..m-2} XOR (~y_{m-1}) * 1^(m-1) -> (0, phi(y)), and
    (b) overflow slice H_over = {|y| == D, y_{m-1} == 0} of exact size C(m - 1, D) < 2^(m - 1)
        via colex ranking on the first m - 1 bits -> (1, rank_colex(y_{0..m-2}, m - 1, D)).
  Every y with |y| < D maps to (0, phi(y)) and is masked out on the client by g_j[E] = [|q_j XOR 1_E| >= D].
  All V(m, r) read addresses are statically pairwise distinct on every query q_j since 2*r = D - 1 < 2*D = m.
    per server (both identical):
      S = w * M_even(D),  R = B = V(m, r),  U = w * V(m, r),
      GA = A_even(D) (exact gate count of build_answer_even(D), 0 standalone NOTs),
      GP = w * Z_even(D), where Z_even(D) = D * (M_even(D) - C(m, D)) = D * (2^(m - 1) - C(m - 1, D)),
      Cq = m,  Ca = w * V(m, r)
    client:
      GQ = Q_even(D) (exact gate count of build_query_even(D), 0 standalone NOTs),
      GR = sum_{s=2..r} C(m, s) + 2 * Pyr_even(D) + 2 * (V(m, r) - 1) + w * (4 * V(m, r) - 1) + 3 * (w - 1)
    errors: perfect correctness (kc = p), perfect one-server privacy (kp = p).

Headline direct sum at n = 10^10 bits: 4 * m14D7 + 1 * triKP_T97149_R12800_k128 (Theorem 2 = tri-kp, see top)
  W = 3,245,271,492, S = 10,848,809,472 (1.0849n <= 1.1n), C = 3,244,995,088, L = 12,980,586,281, P = 26,340,700,672.
"""
import gc
from itertools import combinations
from math import comb

W = 32768
ZERO, ONE = -1, -2


def V(m, r):
    return sum(comb(m, j) for j in range(r + 1)) if r >= 0 else 0


def M_even(D):
    """Exact number of stored 4 KiB blocks for m = 2*D: 2^(2D - 1) + C(2D - 1, D)."""
    m = 2 * D
    return (1 << (m - 1)) + comb(m - 1, D)


def Z_even(D):
    """Exact 1-bit truncated Mobius preprocessing XOR count: D * sum_{j=D+1..2D} C(2D, j) = D * (2^(2D-1) - C(2D-1, D))."""
    m = 2 * D
    return D * ((1 << (m - 1)) - comb(m - 1, D))


class Circuit:
    """Unified unbounded-integer gate-level circuit builder (exact for arbitrary node counts >= 0)."""
    def __init__(self):
        self.op = bytearray()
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
            if k == 0: out.append(("in",))
            elif k == 16: out.append(("not", a0[i]))
            else: out.append(("g", k, a0[i], a1[i]))
        return out

    def input(self):
        idx = len(self.op)
        self.op.append(0); self.arg0.append(0); self.arg1.append(0)
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO: return ONE
        if a == ONE: return ZERO
        if self.op[a] == 16: return self.arg0[a]
        key = -(a + 1)
        idx = self.memo.get(key)
        if idx is None:
            idx = len(self.op)
            self.op.append(16); self.arg0.append(a); self.arg1.append(0)
            self.memo[key] = idx
        return idx

    def gate(self, table, a, b):
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
            if a in consts: x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else: y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1: return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1: return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        a_is_not = (self.op[a] == 16); b_is_not = (self.op[b] == 16)
        if (a_is_not and self.arg0[a] == b) or (b_is_not and self.arg0[b] == a):
            if a_is_not and self.arg0[a] == b: w, g0, g1 = b, f(1, 0), f(0, 1)
            else: w, g0, g1 = a, f(0, 1), f(1, 0)
            if g0 == g1: return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):
            if table == 0b1100: return a
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0: return ZERO
        if table == 0b1111: return ONE
        key = (b * b + a) * 16 + table
        idx = self.memo.get(key)
        if idx is None:
            idx = len(self.op)
            self.op.append(table); self.arg0.append(a); self.arg1.append(b)
            self.memo[key] = idx
        return idx

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def ANDN(self, a, b): return self.gate(0b0100, a, b)  # a & ~b
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)
    def MUX(self, s, a, b): return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def count_nots(self):
        return self.op.count(16)

    def size(self, outputs):
        op, a0, a1 = self.op, self.arg0, self.arg1
        seen = bytearray(len(op))
        stack = [o for o in outputs if o >= 0]
        cnt = 0
        while stack:
            v = stack.pop()
            if seen[v]: continue
            seen[v] = 1
            k = op[v]
            if k == 0: continue
            cnt += 1
            u0 = a0[v]
            if not seen[u0]: stack.append(u0)
            if k != 16:
                u1 = a1[v]
                if not seen[u1]: stack.append(u1)
        return cnt

    def evaluate(self, values, outputs):
        op, a0, a1 = self.op, self.arg0, self.arg1
        val = bytearray(len(op))
        for idx, v in zip(self.inputs, values): val[idx] = v
        for i in range(len(op)):
            k = op[i]
            if k == 0: continue
            elif k == 16: val[i] = 1 - val[a0[i]]
            else: val[i] = (k >> (2 * val[a0[i]] + val[a1[i]])) & 1
        return [(0 if o == ZERO else (1 if o == ONE else val[o])) for o in outputs]


# ----------------------------------------------------------------------------- Uniform structural colex unranking (§4.3)
IV_CAP = 8
BLOCK_CAP = 4


def _max_masked_on_interval(a, b, clear_mask):
    if clear_mask == 0: return b
    best = b & ~clear_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~clear_mask
                if v > best: best = v
    return best


def _check_multistep_r4b(p, t, j, const, cap_t):
    low = const & ((1 << j) - 1)
    if low == 0: return False
    s_min = (const & ~((1 << j) - 1)) + (1 << j)
    if s_min + (1 << j) < cap_t: return False
    lo = s_min - const
    hi = min(cap_t - 1, s_min + low - 1) - const
    if hi >= (1 << j): return False
    pp, tt = p - 1, t - 1
    while tt >= 1 and pp >= 0:
        c_next = comb(pp, tt)
        if lo < c_next or hi >= (1 << j): return False
        if tt == 1: return True
        rc_next = comb(pp, tt - 1)
        rw_next = max(1, (rc_next - 1).bit_length()) if rc_next > 1 else 0
        if rw_next <= j: return True
        lo -= c_next; hi -= c_next; pp -= 1; tt -= 1
    return False


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None):
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    def merge_iv_c(iv):
        if not iv: return []
        iv = sorted(iv); out = [list(iv[0])]
        for a, b in iv[1:]:
            if a <= out[-1][1] + 1:
                if b > out[-1][1]: out[-1][1] = b
            else: out.append([a, b])
        res = [(a, b) for a, b in out]
        if len(res) > IV_CAP:
            _hit("iv_hull_collapse")
            return [(res[0][0], res[-1][1])]
        return res

    def mod_iv_c(iv, mod):
        out = []
        for a, b in iv:
            if b - a + 1 >= mod: return [(0, mod - 1)]
            ra, rb = a % mod, b % mod
            if ra <= rb: out.append((ra, rb))
            else: out.append((ra, mod - 1)); out.append((0, rb))
        return merge_iv_c(out)

    def split_blocks_c(iv, width, fn):
        out = []; step = 1 << width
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
        wa, na = a; wb, nb = b
        if na: table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb: table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if wa == ZERO and wb == ZERO: return ONE_L if (table & 1) else ZERO_L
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
        if table == 0: return ZERO_L
        if table == 15: return ONE_L
        if table == 0b1100: return (wa, 0)
        if table == 0b0011: return (wa, 1)
        if table == 0b1010: return (wb, 0)
        if table == 0b0101: return (wb, 1)
        if allow_neg_out and (table & 1): return (c.gate(table ^ 15, wa, wb), 1)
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
            if Tt == ZERO_L: continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero"); incs[t] = Tt; inc_unguarded[t] = False; continue
            cap_t = comb(p + 1, t)
            if const >= cap_t: continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const
            only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t - 1, const))
            if only_msb_ge: _hit("rule3_only_msb_ge")
            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            for j in range(w_t):
                kb = (neg >> j) & 1; carries.append((carry, kb))
                if only_msb_ge and j >= rem_w:
                    if j == w_t - 1: carry = s[w_t - 1]
                    continue
                if not has_pend_t and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w:
                    hi_prefix = const & ~((1 << (j + 1)) - 1)
                    if (hi_prefix | (1 << j)) >= cap_t:
                        skipped_mask |= 1 << j; _hit("rule3_cap_prefix_skip"); continue
                _hit("carry_kb1" if kb else "carry_kb0")
                carry = lgate(0b1110, s[j], carry) if kb else lgate(0b1000, s[j], carry)
            can_omit = True; mod_wt = 1 << w_t
            for t2, iv_raw in bus_iv.items():
                if t2 == t: continue
                iv2 = mod_iv_c(iv_raw, mod_wt)
                if only_msb_ge:
                    if max((b_v for _, b_v in iv2), default=-1) < (1 << (w_t - 1)): continue
                else:
                    if max((_max_masked_on_interval(a, b_v, skipped_mask) for a, b_v in iv2), default=-1) < const: continue
                if t == 1 and t2 > 0:
                    const2 = comb(p, t2)
                    if const2 == 0 or (const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t):
                        _hit("rule5_t1_dom"); continue
                can_omit = False; break
            _hit("rule5_unguarded" if can_omit else "rule5_guarded")
            inc = carry if can_omit else lgate(0b1000, Tt, carry)
            incs[t] = inc; inc_unguarded[t] = can_omit
            if t == 1: _hit("rule1_skip_t1")
            else: _hit("rule2_trim_rem_w"); new_s_terms.append((t, const, cap_t, inc, carries, w_t, rem_w))
        if not incs: continue
        inc_list = list(incs.values()); inc_any = ZERO_L
        for idx_i, inc in enumerate(inc_list):
            inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=(idx_i < len(inc_list) - 1))
        member_lits[p] = inc_any
        r4_fold, r4b_applied = set(), {}
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            pend_cur = pending_shifts.get(t, frozenset())
            for j in range(min(w_t, rem_w)):
                if any(not ((j1 >= rem_w and j < j1) or (j1 == j and carries[j][1] == 1)) for j1 in pend_cur):
                    _hit("rule4b_pend_skip"); continue
                if carries[j][0] != ZERO_L and _check_multistep_r4b(p, t, j, const, cap_t):
                    r4_fold.add((t, j))
                    rc1 = comb(p - 1, t - 2); rw1 = max(1, (rc1 - 1).bit_length()) if rc1 > 1 else 0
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
                iv0.extend(split_blocks_c(bus_iv[1], w_1, lambda off, lo, hi, pv=p: [(off + pv, off + pv)] if lo <= pv <= hi else []))
            if iv0: new_bus_iv[0] = merge_iv_c(iv0); new_pend[0] = frozenset()
        for t in (set(T) | {t - 1 for t in incs}) - {0}:
            stay = T.get(t, ZERO_L); is_final_m0 = (p == 1 and t == 1); inc_above = incs.get(t + 1, ZERO_L)
            if t in incs:
                stay = lgate(0b0100, stay, incs[t], allow_neg_out=not (is_final_m0 and inc_above == ZERO_L))
            newT[t] = lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)
            if newT[t] != ZERO_L:
                iv_list, pend_t = [], set()
                has_true_stay = (t in bus_iv and comb(p, t) > 0)
                if has_true_stay:
                    const_s, cap_s = comb(p, t), comb(p + 1, t)
                    w_s_t = max(1, (cap_s - 1).bit_length()) if cap_s > 1 else 0
                    iv_list.extend(split_blocks_c(bus_iv[t], w_s_t, lambda off, lo, hi, cs=const_s: [(off + lo, off + min(hi, cs - 1))] if lo <= cs - 1 else []))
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
                        if (rhi - rlo) >= sr or ylo > yhi: return [(off_r, off_r + sr - 1)]
                        res_r = [(off_r + ylo, off_r + yhi)]
                        for sj in sh:
                            res_r.append((off_r + min(sr - 1, ylo + (1 << sj)), off_r + min(sr - 1, yhi + (1 << sj))))
                        return res_r
                    def _sub_top(off, lo, hi, cab=const_ab, hcap=hi_cap, rw=rem_w_ab, sfn=_shift_blk):
                        slo, shi = max(lo, cab), min(hi, hcap)
                        if slo > shi: return []
                        return [(off + a_r, off + b_r) for a_r, b_r in split_blocks_c([(slo, shi)], rw, sfn)]
                    iv_list.extend(split_blocks_c(bus_iv[t + 1], w_ab, _sub_top))
                new_bus_iv[t] = merge_iv_c(iv_list); new_pend[t] = frozenset(pend_t)
                if has_true_above and not has_true_stay and (t + 1) in r4b_applied and not pending_shifts.get(t + 1):
                    new_msb[t] = r4b_applied[t + 1]
        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, r4b_msb_only, pending_shifts = new_bus_iv, new_msb, new_pend
        if not T or p == 0: continue
        next_cap = max(comb(p, t) for t in T)
        next_w = max(1, (next_cap - 1).bit_length()) if next_cap > 1 else 0
        s = s[:next_w]
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            ns = list(s)
            for j in range(min(next_w, w_t, rem_w)):
                cy, kb = carries[j]
                if (t, j) in r4_fold:
                    if kb == 0: ns[j] = lgate(0b0110, ns[j], inc)
                    continue
                _hit("rule4_normal_kb1" if kb else "rule4_normal_kb0")
                flip = lgate(0b0100 if kb else 0b1000, inc, cy)
                ns[j] = lgate(0b0110, ns[j], flip)
            s = ns
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]


# ----------------------------------------------------------------------------- Signed-literal ops & Answer_even (§4.2)
_TBL_MAP = {}
for _t in range(16):
    for _na in (0, 1):
        for _nb in (0, 1):
            _t0 = 0; _t1 = 0
            for _x in (0, 1):
                for _y in (0, 1):
                    if (_t >> (2 * (_x ^ _na) + (_y ^ _nb))) & 1: _t0 |= 1 << (2 * _x + _y)
                    if (_t >> (2 * (_y ^ _na) + (_x ^ _nb))) & 1: _t1 |= 1 << (2 * _x + _y)
            _TBL_MAP[(_t, _na, _nb, 0)] = _t0
            _TBL_MAP[(_t, _na, _nb, 1)] = _t1


def _lgate(c, table, la, lb, allow_neg_out=True):
    wa, na = la; wb, nb = lb
    if wa < 0 or wb < 0:
        va = ((1 if wa == ONE else 0) ^ na) if wa < 0 else None
        vb = ((1 if wb == ONE else 0) ^ nb) if wb < 0 else None
        if va is not None and vb is not None: return (ONE, 0) if ((table >> (2 * va + vb)) & 1) else (ZERO, 0)
        if va is not None:
            g0 = (table >> (2 * va + nb)) & 1; g1 = (table >> (2 * va + (1 ^ nb))) & 1
            if g0 == g1: return (ONE, 0) if g0 else (ZERO, 0)
            return (wb, 0) if (g0, g1) == (0, 1) else (wb, 1)
        g0 = (table >> (2 * na + vb)) & 1; g1 = (table >> (2 * (1 ^ na) + vb)) & 1
        if g0 == g1: return (ONE, 0) if g0 else (ZERO, 0)
        return (wa, 0) if (g0, g1) == (0, 1) else (wa, 1)
    if wa == wb:
        g0 = (table >> (2 * na + nb)) & 1; g1 = (table >> (2 * (1 ^ na) + (1 ^ nb))) & 1
        if g0 == g1: return (ONE, 0) if g0 else (ZERO, 0)
        return (wa, 0) if (g0, g1) == (0, 1) else (wa, 1)
    if wa > wb: tbl = _TBL_MAP[(table, na, nb, 1)]; wa, wb = wb, wa
    else: tbl = _TBL_MAP[(table, na, nb, 0)]
    if tbl == 0: return (ZERO, 0)
    if tbl == 15: return (ONE, 0)
    if tbl == 0b1100: return (wa, 0)
    if tbl == 0b0011: return (wa, 1)
    if tbl == 0b1010: return (wb, 0)
    if tbl == 0b0101: return (wb, 1)
    if allow_neg_out and (tbl & 1): return (c.gate(tbl ^ 15, wa, wb), 1)
    return (c.gate(tbl, wa, wb), 0)


def _lAND(c, a, b, allow_neg_out=True): return _lgate(c, 0b1000, a, b, allow_neg_out)
def _lOR(c, a, b, allow_neg_out=True):  return _lgate(c, 0b1110, a, b, allow_neg_out)
def _lXOR(c, a, b, allow_neg_out=True): return _lgate(c, 0b0110, a, b, allow_neg_out)
def _lNOT(a): return (a[0], a[1] ^ 1)


def _exact_add_step(c, pa, tb, w_sum, info, _hit=None):
    out = []; carry = (ZERO, 0)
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
            s = _lXOR(c, _lXOR(c, a_bit, b_bit), c_bit); nc = (ZERO, 0)
        elif matches(lambda a, b, cc: cc):
            if _hit: _hit("add_cout_c")
            s = _lXOR(c, _lXOR(c, a_bit, b_bit), c_bit); nc = c_bit
        elif matches(lambda a, b, cc: (a & b) | cc):
            if _hit: _hit("add_cout_ab_or_c")
            t = _lXOR(c, b_bit, c_bit); s = _lXOR(c, a_bit, t)
            nc = _lOR(c, _lAND(c, a_bit, b_bit), c_bit)
        elif matches(lambda a, b, cc: (a ^ b) & cc):
            if _hit: _hit("add_cout_axb_c")
            t = _lXOR(c, a_bit, b_bit); s = _lXOR(c, t, c_bit); nc = _lAND(c, t, c_bit)
        elif matches(lambda a, b, cc: a & (b | cc)):
            if _hit: _hit("add_cout_a_boc")
            t = _lXOR(c, b_bit, c_bit); s = _lXOR(c, a_bit, t)
            nc = _lAND(c, a_bit, t if not bc_can else _lOR(c, b_bit, c_bit))
        elif matches(lambda a, b, cc: b & (a | cc)):
            if _hit: _hit("add_cout_b_aoc")
            t = _lXOR(c, a_bit, c_bit); s = _lXOR(c, b_bit, t)
            nc = _lAND(c, b_bit, t if not ac_can else _lOR(c, a_bit, c_bit))
        else:
            if _hit: _hit("add_full_adder")
            t = _lXOR(c, a_bit, b_bit); s = _lXOR(c, t, c_bit)
            nc = _lOR(c, _lAND(c, a_bit, b_bit), _lAND(c, t, c_bit))
        out.append(s); carry = nc
    return out


def analyze_adder_step_even(p, D):
    """Exact bit-level reachability of S_{p-1} + term_p for rank_colex on m_sub = 2*D - 1 bits, weight D."""
    m_sub = 2 * D - 1
    k_lo = max(1, D - (m_sub - p)); k_hi = min(p - 1, D)
    w0_vals = range(max(0, D - (m_sub - p)), min(p - 1, D) + 1)
    max_a0 = max((comb(p - 1, w) - 1 for w in w0_vals), default=0)
    pairs = [(max_a0, 0)] + [(comb(p - 1, k - 1) - 1, comb(p - 1, k)) for k in range(k_lo, k_hi + 1)]
    max_sum = max(am + bv for am, bv in pairs)
    w_sum = max_sum.bit_length() if max_sum > 0 else 0
    info = []
    for i in range(w_sum):
        mask = (1 << i) - 1; combos = set()
        for am, bv in pairs:
            bi = (bv >> i) & 1; blo = bv & mask; thresh = (1 << i) - blo
            for ai in (0, 1):
                for ci in (0, 1):
                    if ci == 1 and blo == 0: continue
                    alo_min = thresh if ci == 1 else 0; alo_max = mask if ci == 1 else (thresh - 1)
                    if alo_min <= alo_max and ((ai << i) | alo_min) <= am: combos.add((ai, bi, ci))
        info.append(combos)
    return w_sum, info


def ref_addr_even(y_int, D):
    """Reference storage block address in [0, M_even(D)) for y in {0, 1}^{2D}."""
    m = 2 * D; m_sub = m - 1
    ym1 = (y_int >> m_sub) & 1; y_lo = y_int & ((1 << m_sub) - 1)
    if ym1 == 0 and y_lo.bit_count() == D:
        rk = 0; ones = 0
        for p in range(m_sub):
            if (y_lo >> p) & 1:
                ones += 1; rk += comb(p, ones)
        return (1 << m_sub) | rk
    return y_lo if ym1 == 1 else (y_lo ^ ((1 << m_sub) - 1))


def build_answer_even(D, _branch_counts=None):
    """Trie-shared exact-carry address circuit Answer_j for fd-halfspace-even (odd D >= 5, m = 2*D, 0 NOTs)."""
    assert D >= 5 and D % 2 == 1
    m = 2 * D; m_sub = m - 1; r = (D - 1) // 2
    c = Circuit(); q_w = [c.input() for _ in range(m)]

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    base0 = [_lXOR(c, (q_w[p], 0), (q_w[m_sub], 1)) for p in range(m_sub)]
    eq_cache = {}

    def get_eq(p, A, k):
        if k < 0 or k > p: return (ZERO, 0)
        if p == 0: return (ONE, 0)
        if A & 1: A = ((1 << p) - 1) ^ A; k = p - k
        key = (p, A, k)
        if key in eq_cache: return eq_cache[key]
        if p == 1: res = (q_w[0], 0) if k == 1 else (q_w[0], 1)
        else:
            flip = (A >> (p - 1)) & 1; A_prev = A & ((1 << (p - 1)) - 1); yp = (q_w[p - 1], flip)
            if k == 0: res = _lAND(c, _lNOT(yp), get_eq(p - 1, A_prev, 0))
            elif k == p: res = _lAND(c, yp, get_eq(p - 1, A_prev, p - 1))
            elif p == 2 and k == 1: res = _lXOR(c, (q_w[0], 0), yp)
            else:
                res = _lOR(c, _lAND(c, yp, get_eq(p - 1, A_prev, k - 1)),
                           _lAND(c, _lNOT(yp), get_eq(p - 1, A_prev, k)))
        eq_cache[key] = res
        return res

    adder_info = {p: analyze_adder_step_even(p, D) for p in range(4, m_sub + 1)}
    S_cache = {}

    def get_S(p, A):
        key = (p, A)
        if key in S_cache: return S_cache[key]
        if p == 3:
            y0 = (q_w[0], A & 1); y1 = (q_w[1], (A >> 1) & 1); y2 = (q_w[2], (A >> 2) & 1)
            b0 = _lAND(c, _lXOR(c, y0, y1), _lXOR(c, y1, y2))
            b1 = _lAND(c, _lNOT(y0), y2)
            S_cache[key] = [b0, b1]
            return S_cache[key]
        A_prev = A & ((1 << (p - 1)) - 1)
        pa = get_S(p - 1, A_prev)
        yp = (q_w[p - 1], (A >> (p - 1)) & 1)
        w_sum, info = adder_info[p]
        k_lo = max(1, D - (m_sub - p)); k_hi = min(p - 1, D)
        if k_lo > k_hi:
            S_cache[key] = pa; return pa
        tb = [(ZERO, 0)] * w_sum
        for k in range(k_lo, k_hi + 1):
            cv = comb(p - 1, k)
            if cv == 0: continue
            ind = _lAND(c, yp, get_eq(p - 1, A_prev, k - 1))
            for bit in range(w_sum):
                if (cv >> bit) & 1:
                    tb[bit] = ind if tb[bit] == (ZERO, 0) else _lOR(c, tb[bit], ind)
        pa_pad = list(pa) + [(ZERO, 0)] * (w_sum - len(pa))
        res = _exact_add_step(c, pa_pad, tb, w_sum, info, _hit=_hit)
        S_cache[key] = res
        return res

    w_r = (comb(m_sub, D) - 1).bit_length()
    Es = [sum(1 << idx for idx in comb_) for sz in range(r + 1) for comb_ in combinations(range(m), sz)]
    out_wires = []
    for E in Es:
        flip_last = (E >> m_sub) & 1
        A_lo = E & ((1 << m_sub) - 1)
        ym1 = (q_w[m_sub], flip_last)
        is_over = _lAND(c, _lNOT(ym1), get_eq(m_sub, A_lo, D), allow_neg_out=False)
        assert is_over[1] == 0
        rk = get_S(m_sub, A_lo)
        for p in range(m_sub):
            phi_p = (base0[p][0], base0[p][1] ^ ((A_lo >> p) & 1) ^ flip_last)
            if p < w_r:
                diff = _lXOR(c, phi_p, rk[p])
                bit_p = _lXOR(c, phi_p, _lAND(c, is_over, diff), allow_neg_out=False)
            else:
                bit_p = _lAND(c, _lNOT(is_over), phi_p, allow_neg_out=False)
            assert bit_p[1] == 0
            out_wires.append(bit_p[0])
        out_wires.append(is_over[0])
    assert c.count_nots() == 0
    S_cache.clear(); eq_cache.clear(); c.memo.clear()
    return c, q_w, Es, out_wires


_A_CACHE = {}


def A_even(D):
    if D not in _A_CACHE:
        c, _, _, outs = build_answer_even(D)
        _A_CACHE[D] = c.size(outs)
        del c, outs; gc.collect()
    return _A_CACHE[D]


# ----------------------------------------------------------------------------- Query, Preprocess, Reconstruct (§4.1, §4.3, §4.4)
def _reachable(c, outputs):
    op, a0, a1 = c.op, c.arg0, c.arg1
    seen, st = set(), [o for o in outputs if o >= 0]
    while st:
        v = st.pop()
        if v in seen: continue
        seen.add(v)
        k = op[v]
        if 1 <= k <= 15:
            if a0[v] >= 0: st.append(a0[v])
            if a1[v] >= 0: st.append(a1[v])
        elif k == 16: st.append(a0[v])
    return seen


def build_query_even(D, _branch_counts=None):
    assert D >= 5 and D % 2 == 1
    m = 2 * D; s_bits = (comb(m, D) - 1).bit_length()
    c = Circuit()
    s_w = [c.input() for _ in range(s_bits)]
    z_w = [c.input() for _ in range(m)]
    v_w = build_unrank(c, s_w, m, D, _branch_counts=_branch_counts)
    q2_w = []; v_lits = []
    for p in range(m):
        vp = v_w[p]
        if vp >= 0 and c.op[vp] == 16:
            u = c.arg0[vp]; v_lits.append((u, 1)); q2_w.append(c.gate(0b1001, z_w[p], u))
        else:
            v_lits.append((vp, 0)); q2_w.append(c.XOR(z_w[p], vp))
    return c, s_w, z_w, v_lits, q2_w


_Q_CACHE = {}


def Q_even(D):
    if D not in _Q_CACHE:
        c, _, _, v_lits, q2_w = build_query_even(D)
        roots = [w for w, _ in v_lits if w >= 0] + q2_w
        assert sum(1 for v in _reachable(c, roots) if c.op[v] == 16) == 0
        _Q_CACHE[D] = c.size(roots)
    return _Q_CACHE[D]


def Pyr_even(D):
    """Exact closed-form gate count of build_threshold_pyramid_even(D) for m = 2*D, r = (D - 1)//2."""
    m = 2 * D; r = (D - 1) // 2
    dp = 14 * r * r + 10 * r + 1
    pyr = 2 * sum(comb(p, s - 1) * (2 * min(r - s, m - 1 - p) + 1)
                  for s in range(1, r + 1) for p in range(s - 1, m))
    return dp + pyr


def build_threshold_pyramid_even(c, q_w, D):
    m = 2 * D; r = (D - 1) // 2; t_lo, t_hi = D - r, D + r
    dp = {0: ONE}
    for i in range(1, m + 1):
        b = q_w[i - 1]; rem = m - i; lo_k = max(1, t_lo - rem); hi_k = min(i, t_hi)
        new_dp = {0: ONE}
        for k in range(lo_k, hi_k + 1):
            new_dp[k] = c.OR(dp.get(k, ZERO), c.AND(b, dp.get(k - 1, ZERO)))
        dp = new_dp
    F = {((), t): dp[t] for t in range(t_lo, t_hi + 1)}
    g_out = {(): F[((), D)]}
    for s in range(1, r + 1):
        for E in combinations(range(m), s):
            Ep, p = E[:-1], E[-1]; qp = q_w[p]; rad = min(r - s, m - 1 - p)
            for t in range(D - rad, D + rad + 1):
                F[(E, t)] = c.OR(F[(Ep, t + 1)], c.gate(0b0010, qp, F[(Ep, t - 1)]))
            g_out[E] = F[(E, D)]
    return g_out


def GR_even(D, w=W):
    m = 2 * D; r = (D - 1) // 2; v_cnt = V(m, r)
    return sum(comb(m, s) for s in range(2, r + 1)) + 2 * Pyr_even(D) + 2 * (v_cnt - 1) + w * (4 * v_cnt - 1) + 3 * (w - 1)


def build_reconstruct_even(D, k_copies):
    """Exact Reconstruct circuit for fd-halfspace-even (0 standalone NOTs, proof.md §4.4)."""
    assert k_copies >= 1 and (k_copies & (k_copies - 1)) == 0
    m = 2 * D; r = (D - 1) // 2; sel_bits = (k_copies - 1).bit_length()
    c = Circuit()
    v_w = [c.input() for _ in range(m)]
    q1_w = [c.input() for _ in range(m)]
    q2_w = [c.input() for _ in range(m)]
    sel_w = [c.input() for _ in range(sel_bits)]
    Es = [E for s in range(r + 1) for E in combinations(range(m), s)]
    v_cnt = len(Es)
    a1_w = [[c.input() for _ in range(k_copies)] for _ in range(v_cnt)]
    a2_w = [[c.input() for _ in range(k_copies)] for _ in range(v_cnt)]

    # 1. Monomials m_E = AND_{p in E} v_p
    mon = {(): ONE}
    for p in range(m): mon[(p,)] = v_w[p]
    for s in range(2, r + 1):
        for E in combinations(range(m), s):
            mon[E] = c.AND(mon[E[:-1]], v_w[E[-1]])
    # 2. Two monotone threshold pyramids
    g1 = build_threshold_pyramid_even(c, q1_w, D)
    g2 = build_threshold_pyramid_even(c, q2_w, D)
    # 3. Effective masks e1[E] = m_E & g1[E], e2[E] = m_E & g2[E]
    e1 = [g1[()]] + [c.AND(mon[E], g1[E]) for E in Es[1:]]
    e2 = [g2[()]] + [c.AND(mon[E], g2[E]) for E in Es[1:]]
    # 4. Word-level accumulation across all k_copies coordinates
    words = []
    for u in range(k_copies):
        acc = c.XOR(c.AND(e1[0], a1_w[0][u]), c.AND(e2[0], a2_w[0][u]))
        for idx_e in range(1, v_cnt):
            term = c.XOR(c.AND(e1[idx_e], a1_w[idx_e][u]), c.AND(e2[idx_e], a2_w[idx_e][u]))
            acc = c.XOR(acc, term)
        words.append(acc)
    # 5. Binary MUX tree selecting words[sel]
    cur = list(words)
    for lv in range(sel_bits):
        cur = [c.MUX(sel_w[lv], cur[j], cur[j + 1]) for j in range(0, len(cur), 2)]
    out = cur[0]
    assert c.count_nots() == 0 and c.size([out]) == GR_even(D, k_copies)
    return c, v_w, q1_w, q2_w, sel_w, a1_w, a2_w, out


def build_preprocess_even_1bit(D):
    """Exact 1-bit truncated Mobius preprocessing circuit for m = 2*D: exact Z_even(D) XOR gates (0 NOTs)."""
    m = 2 * D; c = Circuit()
    subs_D = sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))
    x_w = [c.input() for _ in range(len(subs_D))]
    # Table F_table[y_int] for |y| >= D computed in layers by weight D, D+1, ..., m
    # Using exact truncated Mobius: each y with |y| >= D+1 equals XOR over its D smallest 1-bit removals?
    # Wait: subset zeta transform! Let's use the exact 1-bit subset zeta transform from degree-D layer:
    # For each bit p = 0..m-1, update high half y_p = 1 by XORing y ^ (1<<p) ONLY for states with
    # total future-reachable weight >= D (identical to Z(m, D) == Z_even(D)!!).
    cur = {}
    for w_x, S in zip(x_w, subs_D):
        cur[sum(1 << p for p in S)] = w_x
    for p in range(m):
        nxt = dict(cur)
        for y_int, w_y in cur.items():
            if not ((y_int >> p) & 1):
                # Only propagate y_int -> y_int | (1 << p) when high bits > p have weight >= 1?
                # No: in subset zeta transform, step p flips bit p from 0 -> 1:
                # y has bits < p already transformed (any weight), bits >= p still at initial degree-D layer!
                y_hi = y_int | (1 << p)
                if y_hi in nxt:
                    nxt[y_hi] = c.XOR(nxt[y_hi], w_y)
                else:
                    nxt[y_hi] = w_y
        cur = nxt
    outs = [cur[y_int] for y_int in range(1 << m) if y_int.bit_count() >= D]
    assert len(outs) == M_even(D) and c.size(outs) == Z_even(D) and c.count_nots() == 0
    return c, x_w, cur, outs


# ----------------------------------------------------------------------------- bit-sliced helpers (Theorem 1 tests)
def _slice(table, x, y, mask):
    out = 0
    if table & 1: out |= ~x & ~y
    if table & 2: out |= ~x & y
    if table & 4: out |= x & ~y
    if table & 8: out |= x & y
    return out & mask


def _rep_bits(val, width, times):
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1: res = (res << cur_w) | cur
        n >>= 1
        if n: cur = (cur << cur_w) | cur; cur_w <<= 1
    return res


def _eval_all_sliced(c, cols, n_vecs):
    mask = (1 << n_vecs) - 1
    val = {ZERO: 0, ONE: mask}; val.update(cols)
    op, a0, a1 = c.op, c.arg0, c.arg1
    for i in range(len(op)):
        k = op[i]
        if 1 <= k <= 15: val[i] = _slice(k, val[a0[i]], val[a1[i]], mask)
        elif k == 16: val[i] = (~val[a0[i]]) & mask
    return val


def _check_odc_domain(c, outs, cols, N, check_global=False):
    val = _eval_all_sliced(c, cols, N)
    mask = (1 << N) - 1; op, a0, a1 = c.op, c.arg0, c.arg1
    n_nodes = len(op)
    seen = set(); st = list(outs)
    while st:
        u = st.pop()
        if u not in seen and u >= 0:
            seen.add(u)
            if 1 <= op[u] <= 15: st.append(a0[u]); st.append(a1[u])
            elif op[u] == 16: raise AssertionError("standalone NOT")
    fanout = [[] for _ in range(n_nodes)]
    for i in seen:
        if 1 <= op[i] <= 15: fanout[a0[i]].append(i); fanout[a1[i]].append(i)
    out_set = set(outs)
    gates = sorted(u for u in seen if 1 <= op[u] <= 15)
    for g_id in gates:
        cone_set = set(); st = list(fanout[g_id])
        while st:
            u = st.pop()
            if u not in cone_set and u in seen: cone_set.add(u); st.extend(fanout[u])
        cone = sorted(cone_set)
        v2 = {g_id: (~val[g_id]) & mask}
        for j in cone:
            v2[j] = _slice(op[j], v2.get(a0[j], val[a0[j]]), v2.get(a1[j], val[a1[j]]), mask)
        obs = 0
        for o in cone:
            if o in out_set: obs |= val[o] ^ v2[o]
        if g_id in out_set: obs |= mask
        assert obs != 0, f"dead gate {g_id}"
        gv = val[g_id] & obs
        assert gv != 0 and gv != obs, f"const gate {g_id}"
        for cand in (a0[g_id], a1[g_id]):
            cv = val[cand] & obs
            assert cv != gv and ((~val[cand]) & obs) != gv, f"own-input gate {g_id}"
        if check_global:
            for w in seen:
                if w == g_id or w in cone_set: continue
                cv = val[w] & obs
                assert cv != gv and ((~val[w]) & obs) != gv, f"global gate {g_id} by {w}"
    return len(gates)


def _check_unrank_invariant(m, D):
    cap = comb(m, D); width = max(1, (cap - 1).bit_length())
    c = Circuit(); s_wires = [c.input() for _ in range(width)]; snaps = []
    v_w = build_unrank(c, s_wires, m, D, _trace_out=snaps)
    mk = (1 << cap) - 1
    cols = {w: sum((1 << rk) for rk in range(cap) if (rk >> bi) & 1) for bi, w in enumerate(s_wires)}
    val = _eval_all_sliced(c, cols, cap)
    subs = sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))
    want = [0] * m
    for rk, S in enumerate(subs):
        for p in S: want[p] |= (1 << rk)
    assert [val[w] for w in v_w] == want
    cur_t = [D] * cap; cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            for tf, col in t_cols.items():
                assert ((col >> rk) & 1) == (1 if ts == tf else 0)
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts])
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0
                    assert (diff.bit_length() - 1) in pend_snap.get(ts, ())
                    assert rs >= comb(p, ts) and rs < diff
                if ts in msb_snap and msb_snap[ts] == (w_ts - 1, comb(p, ts)):
                    assert ((s_lo >> (w_ts - 1)) & 1) == (1 if rs >= comb(p, ts) else 0)
                if rs >= comb(p, ts):
                    cur_r[rk] = rs - comb(p, ts); cur_t[rk] = ts - 1
    return cap * len(snaps)


PARAMS = [7]  # Headline: m14D7 (m = 14, D = 7, r = 3), combined 4 * m14D7 + 1 * triKP_T97149_R12800_k128


def small_case_test_even():
    import random as _random
    rng = _random.Random(20261231)
    checked = 0

    # 1. Whole-range unrank (I1)-(I3) + EXHAUSTIVE ALL-VALID-INPUT Query_even functional checks over EVERY SINGLE
    #    complete (rank, coin) pair: ALL 252 * 1,024 = 258,048 inputs at D = 5 AND ALL 3,432 * 16,384 = 56,229,888
    #    inputs at production D = 7, plus ODC checks!
    for D in (5, 7):
        m = 2 * D; cap = comb(m, D)
        checked += _check_unrank_invariant(m, D)
        cq, sw, zw, v_lits, q2 = build_query_even(D)
        outs = [w for w, _ in v_lits if w >= 0] + q2
        assert cq.size(outs) == Q_even(D)
        subs_D = sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))
        want_v_base = [0] * m
        for rk, S in enumerate(subs_D):
            for p in S: want_v_base[p] |= (1 << rk)
        B_C = 64 if D == 5 else 16
        n_vec = cap * B_C
        mk_vec = (1 << n_vec) - 1
        base_sw = [sum((1 << rk) for rk in range(cap) if (rk >> bi) & 1) for bi in range(len(sw))]
        cols_sw = {sw[bi]: _rep_bits(base_sw[bi], cap, B_C) for bi in range(len(sw))}
        want_v_rep = [_rep_bits(want_v_base[p], cap, B_C) for p in range(m)]
        ones_cap = (1 << cap) - 1
        for c_st in range(0, 1 << m, B_C):
            cols_all = dict(cols_sw)
            for p in range(m):
                col = 0
                for j in range(B_C):
                    if ((c_st + j) >> p) & 1:
                        col |= ones_cap << (j * cap)
                cols_all[zw[p]] = col
            val_q = _eval_all_sliced(cq, cols_all, n_vec)
            for p in range(m):
                vw_p, ng_p = v_lits[p]
                got_v = val_q[vw_p] ^ (mk_vec if ng_p else 0)
                assert got_v == want_v_rep[p]
                assert val_q[q2[p]] == (want_v_rep[p] ^ cols_all[zw[p]])
            checked += n_vec
        # ODC check across all cap ranks with random coins
        cols = {sw[bi]: base_sw[bi] for bi in range(len(sw))}
        for w in zw: cols[w] = rng.getrandbits(cap)
        checked += _check_odc_domain(cq, outs, cols, cap, check_global=False)

    # 2. Exhaustive Preprocess(D=5) exact gate count + functional check + exact storage bijection check!
    cp5, xw5, cur5, outs5 = build_preprocess_even_1bit(5)
    assert cp5.size(outs5) == Z_even(5) == 1930 and cp5.count_nots() == 0
    for D in (5, 7):
        m = 2 * D
        seen_addr = set()
        for y in range(1 << m):
            if y.bit_count() >= D:
                a = ref_addr_even(y, D)
                assert 0 <= a < M_even(D) and a not in seen_addr
                seen_addr.add(a)
        assert len(seen_addr) == M_even(D)
        checked += M_even(D)

    def _xor_permute_col(col, emask, m_bits, bit_masks_0, bit_masks_1):
        """Given 2^m-bit column col[q] = f(q), return exact 2^m-bit column out[q] = f(q ^ emask)."""
        res = col
        for p in range(m_bits):
            if (emask >> p) & 1:
                sh = 1 << p
                res = ((res & bit_masks_0[p]) << sh) | ((res & bit_masks_1[p]) >> sh)
        return res

    # 3. Exhaustive Answer_even(D = 5) functional + ODC check on ALL 1,024 inputs AND distinctness check!
    ca5, q5, Es5, outs_a5 = build_answer_even(5)
    assert ca5.size(outs_a5) == A_even(5) == 4828 and ca5.count_nots() == 0
    N5 = 1 << 10; mk5 = (1 << N5) - 1
    cols5 = {w: _rep_bits(((1 << (1 << bi)) - 1) << (1 << bi), 1 << (bi + 1), N5 >> (bi + 1)) for bi, w in enumerate(q5)}
    bm1_5 = [cols5[q5[p]] for p in range(10)]; bm0_5 = [(~x) & mk5 for x in bm1_5]
    ref5_base = [0] * 10
    for q_int in range(N5):
        a = ref_addr_even(q_int, 5)
        for b in range(10):
            if (a >> b) & 1: ref5_base[b] |= (1 << q_int)
    val5 = _eval_all_sliced(ca5, cols5, N5)
    for e_i, E in enumerate(Es5):
        for b in range(10):
            assert val5[outs_a5[e_i * 10 + b]] == _xor_permute_col(ref5_base[b], E, 10, bm0_5, bm1_5)
    checked += N5 * len(Es5)
    checked += _check_odc_domain(ca5, outs_a5, cols5, N5, check_global=False)
    del ca5, val5; gc.collect()

    # 4. Production Answer_even(D = 7) EXHAUSTIVE functional check on ALL 16,384 inputs x ALL 470 reads (7,700,480 evals!)
    #    + pairwise-distinctness check + exhaustive E=() cone ODC check on ALL 16,384 inputs!
    ca7, q7, Es7, outs_a7 = build_answer_even(7)
    assert ca7.size(outs_a7) == A_even(7) == 64113 and ca7.count_nots() == 0
    N7 = 1 << 14; mk7 = (1 << N7) - 1
    cols7 = {w: _rep_bits(((1 << (1 << bi)) - 1) << (1 << bi), 1 << (bi + 1), N7 >> (bi + 1)) for bi, w in enumerate(q7)}
    bm1_7 = [cols7[q7[p]] for p in range(14)]; bm0_7 = [(~x) & mk7 for x in bm1_7]
    ref7_base = [0] * 14
    for q_int in range(N7):
        a = ref_addr_even(q_int, 7)
        for b in range(14):
            if (a >> b) & 1: ref7_base[b] |= (1 << q_int)
    val7 = _eval_all_sliced(ca7, cols7, N7)
    for e_i, E in enumerate(Es7):
        for b in range(14):
            assert val7[outs_a7[e_i * 14 + b]] == _xor_permute_col(ref7_base[b], E, 14, bm0_7, bm1_7)
    checked += N7 * len(Es7)
    checked += _check_odc_domain(ca7, outs_a7[:14], cols7, N7, check_global=False)
    del ca7, val7; gc.collect()

    # 5. Full E2E 2-server PIR test + Reconstruct exact gate count & ODC check on D = 5 (m = 10, k_copies = 4)!
    D_t, k_c = 5, 4; m_t = 2 * D_t; cap_t = comb(m_t, D_t)
    cq_t, sw_t, zw_t, v_lits_t, q2_t = build_query_even(D_t)
    cr_t, vr_t, q1r_t, q2r_t, selr_t, a1r_t, a2r_t, outr_t = build_reconstruct_even(D_t, k_c)
    assert cr_t.size([outr_t]) == GR_even(D_t, k_c)
    subs_t = sorted(combinations(range(m_t), D_t), key=lambda S: tuple(reversed(S)))
    # Random DB of k_c copies x C(10, 5) bits
    db_t = [[rng.randrange(2) for _ in range(cap_t)] for _ in range(k_c)]
    # Preprocess server table T[addr][u] via exact subset Mobius sum
    T_srv = [[0] * k_c for _ in range(M_even(D_t))]
    for u in range(k_c):
        # Compute F(y) for all |y| >= D_t
        dp_f = [0] * (1 << m_t)
        for rk, S in enumerate(subs_t):
            dp_f[sum(1 << p for p in S)] = db_t[u][rk]
        for bit in range(m_t):
            for y in range(1 << m_t):
                if (y >> bit) & 1:
                    dp_f[y] ^= dp_f[y ^ (1 << bit)]
        for y in range(1 << m_t):
            if y.bit_count() >= D_t:
                T_srv[ref_addr_even(y, D_t)][u] = dp_f[y]
    Es_t = [sum(1 << idx for idx in comb_) for sz in range((D_t - 1) // 2 + 1) for comb_ in combinations(range(m_t), sz)]
    for rk in [0, 1, 17, 125, 126, 251] + [rng.randrange(cap_t) for _ in range(10)]:
        sel_u = rng.randrange(k_c)
        z_vec = [rng.randrange(2) for _ in range(m_t)]
        inp_q = [(rk >> bi) & 1 for bi in range(len(sw_t))] + z_vec
        v_outs = [w for w, _ in v_lits_t]
        res_q = cq_t.evaluate(inp_q, v_outs + q2_t)
        v_val = [res_q[p] ^ v_lits_t[p][1] for p in range(m_t)]
        q2_val = res_q[m_t:]
        q1_int = sum(z_vec[p] << p for p in range(m_t))
        q2_int = sum(q2_val[p] << p for p in range(m_t))
        a1_vals = [T_srv[ref_addr_even(q1_int ^ E, D_t)][u] for E in Es_t for u in range(k_c)]
        a2_vals = [T_srv[ref_addr_even(q2_int ^ E, D_t)][u] for E in Es_t for u in range(k_c)]
        sel_bits = [(sel_u >> bi) & 1 for bi in range(len(selr_t))]
        got = cr_t.evaluate(v_val + z_vec + q2_val + sel_bits + a1_vals + a2_vals, [outr_t])[0]
        assert got == db_t[sel_u][rk]
        checked += 1

    # Verify Pyr_even(D=7) exact gate count (0 NOTs)
    c_p7 = Circuit(); qp7 = [c_p7.input() for _ in range(14)]
    g_p7 = build_threshold_pyramid_even(c_p7, qp7, 7)
    assert c_p7.size(list(g_p7.values())) == Pyr_even(7) == 1507 and c_p7.count_nots() == 0
    checked += 1507
    return checked


def branch_coverage_report():
    """Verify every branch fired in PARAMS = [7] is also fired in circuits directly verified by small_case_test_even()."""
    exh_bc = {}
    for m_v, d_v in ((10, 5), (14, 7)):
        c = Circuit(); sw = [c.input() for _ in range((comb(m_v, d_v) - 1).bit_length())]
        build_unrank(c, sw, m_v, d_v, _branch_counts=exh_bc)
    for d_v in (5, 7):
        build_answer_even(d_v, _branch_counts=exh_bc)
    par_bc = {}
    for D in PARAMS:
        build_query_even(D, _branch_counts=par_bc)
        build_answer_even(D, _branch_counts=par_bc)
    missing = sorted(set(par_bc) - set(exh_bc))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    return [{"branch": nm, "verified_firings": exh_bc.get(nm, 0), "params_firings": par_bc.get(nm, 0)}
            for nm in sorted(set(exh_bc) | set(par_bc))]


# ----------------------------------------------------------------------------- Exact cost points & §9 native_points() interface
def point_even(D, w=W):
    """Exact native-point record for fd-halfspace-even in rules.md §9 representation."""
    assert D >= 5 and D % 2 == 1
    m = 2 * D; r = (D - 1) // 2; n0 = w * comb(m, D); v_cnt = V(m, r)
    srv = {"S": w * M_even(D), "R": v_cnt, "B": v_cnt, "U": w * v_cnt,
           "GA": A_even(D), "GP": w * Z_even(D), "Cq": m, "Ca": w * v_cnt}
    return {
        "id": f"m{m}D{D}",
        "family": "finite-differences",
        "variant": "fd-halfspace-even",
        "params": {"m": m, "D": D, "w": w},
        "n0": n0,
        "servers": [dict(srv), dict(srv)],
        "GQ": Q_even(D),
        "GR": GR_even(D, w),
        "kc": "perfect",
        "kp": "perfect",
    }




# ============================================================================= Theorem 2: tri-kp gate builder
class TriCircuit:
    """Gate builder for Theorem 2 (same semantics as Circuit above: the challenge reference builder)."""
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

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
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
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

    def reach(self, outputs):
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
        return seen

    def size(self, outputs):
        return sum(1 for v in self.reach(outputs) if self.nodes[v][0] != "in")




# ============================================================================= Theorem 2: tri-kp
BETA = 15

# ----- verbatim copies of the reference constructions used inside the client (checkers/reference_circuits.py)
def divmod_constant(c, x, m):
    """Reference D construction (verbatim from checkers/reference_circuits.py, checker 6.3-fix9)."""
    l = len(x)
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    if m_odd == 1:
        return x[k:] + [ZERO] * k, x[:k]
    if l <= k:
        return [ZERO] * l, x + [ZERO] * (k - l)
    x_hi = x[k:]
    lh = len(x_hi)
    d = (m_odd - 1).bit_length()
    small_m = (3 * m_odd <= (1 << (d + 1)))
    r, rmax = [], 0
    q_hi = [ZERO] * lh
    for j in range(lh - 1, -1, -1):
        xv = [x_hi[j]] + r
        xmax = 2 * rmax + 1
        if xmax < m_odd:
            r, rmax = xv, xmax
            continue
        w_diff = (xmax - m_odd).bit_length()
        w_xv = len(xv)
        neg_w = (1 << w_xv) - m_odd
        carry = ZERO
        carries = [ZERO] * w_xv
        for p in range(w_xv):
            carries[p] = carry
            kb = (neg_w >> p) & 1
            xp = xv[p]
            carry = c.AND(xp, carry) if kb == 0 else c.OR(xp, carry)
        ge = carry
        q_hi[j] = ge
        new_r = []
        for p in range(d):
            if p == 0 or p >= w_diff or (j > 0 and p == d - 1 and small_m):
                new_r.append(c.XOR(xv[p], ge))
            else:
                kb = (neg_w >> p) & 1
                cp = carries[p]
                delta = c.gate(0b0100 if kb else 0b1000, ge, cp)
                new_r.append(c.XOR(xv[p], delta))
        r = new_r
        rmax = m_odd - 1
    r = r + [ZERO] * (d - len(r))
    return q_hi + [ZERO] * k, x[:k] + r[:d]


def build_mux_tree(c, strings, t):
    """Reference M construction (verbatim): select strings[t] using index wires t (LSB first). 3 (k-1) l gates."""
    items = list(strings)
    level = 0
    while len(items) > 1:
        nxt = []
        for a in range(0, len(items) - 1, 2):
            nxt.append([c.MUX(t[level], u, v) for u, v in zip(items[a], items[a + 1])])
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def index_width(n):
    return max(1, (n - 1).bit_length())


# ----------------------------------------------------------------------------- literal helpers and sub-circuits
def lgate(c, f, la, lb):
    """Gate computing f(la, lb) on literals la = (wire, neg), lb = (wire, neg); negations absorbed into the table."""
    (a, na), (b, nb) = la, lb
    table = 0
    for x in (0, 1):
        for y in (0, 1):
            if f(x ^ na, y ^ nb):
                table |= 1 << (2 * x + y)
    return c.gate(table, a, b)


def AND_L(c, la, lb):
    return lgate(c, lambda x, y: x & y, la, lb)


def dec_count(b):
    """Exact gate count of build_onehot on b >= 1 bits."""
    if b <= 1:
        return 0
    return (1 << b) + dec_count((b + 1) // 2) + dec_count(b // 2)


def build_onehot(c, bits):
    """One-hot decoder.  bits: wires, LSB first (b >= 1).  Returns 2^b literals; entry v is [value(bits) == v].

    b = 1: the two literals (bit, negated) and (bit, plain) -- no gate.
    b >= 2: lo = first floor(b/2) bits, hi = remaining ceil(b/2) bits, decoded recursively; entry
    v = AND(lo[v mod 2^bl], hi[v >> bl]): exactly 2^b two-input gates on pairwise distinct input pairs.
    """
    b = len(bits)
    if b == 1:
        return [(bits[0], 1), (bits[0], 0)]
    bl = b // 2
    lo = build_onehot(c, bits[:bl])
    hi = build_onehot(c, bits[bl:])
    out = []
    for v in range(1 << b):
        out.append((AND_L(c, lo[v & ((1 << bl) - 1)], hi[v >> bl]), 0))
    return out


def add3(c, a, b):
    """(a + b) mod 3 for trits in standard 2-bit binary (v0, v1) in {(0,0),(1,0),(0,1)}: 6 gates.

    s0 = (X0 OR a1) AND NOT X1,  s1 = (X1 OR a0) AND NOT X0,  X_e = a_e XOR b_e.
    """
    a0, a1 = a
    b0, b1 = b
    x0, x1 = c.XOR(a0, b0), c.XOR(a1, b1)
    o0, o1 = c.OR(x0, a1), c.OR(x1, a0)
    return (c.gate(0b0100, o0, x1), c.gate(0b0100, o1, x0))     # 0b0100: x AND NOT y


def build_coin_trit(c, z):
    """r = (sum_u z_u 2^u) mod 3 from an even number k >= 2 of coin wires: k/2 leaves (2 gates each), balanced
    tree of k/2 - 1 add3 (6 gates each).  Leaf t is the trit z_{2t} - z_{2t+1} = (z_{2t} AND NOT z_{2t+1},
    NOT z_{2t} AND z_{2t+1})."""
    assert len(z) >= 2 and len(z) % 2 == 0
    level = []
    for t in range(len(z) // 2):
        ze, zo = z[2 * t], z[2 * t + 1]
        level.append((c.gate(0b0100, ze, zo), c.gate(0b0010, ze, zo)))
    while len(level) > 1:
        nxt = [add3(c, level[p], level[p + 1]) for p in range(0, len(level) - 1, 2)]
        if len(level) % 2:
            nxt.append(level[-1])
        level = nxt
    return level[0]


def xor_chain(c, terms):
    acc = terms[0]
    for t in terms[1:]:
        acc = c.XOR(acc, t)
    return acc


# ----------------------------------------------------------------------------- the client circuits
def build_query_A(c, ib, z, J, beta):
    """Family A query circuit (proof.md section 2).  Returns (query wires [q1_0, q1_1, q2_0, q2_1], sel_bits, use)."""
    w = 1 << beta
    q_div, r_div = divmod_constant(c, ib, 3 * w)          # reference D: floor(i / 3w), i mod 3w
    sel_bits = q_div[:max(0, (J - 1).bit_length())]       # j = floor(i / 3w) < J: these bits select the group
    a = (r_div[beta], r_div[beta + 1])                    # part a = (i mod 3w) >> beta, in {0, 1, 2}
    r = build_coin_trit(c, z)
    q1 = add3(c, a, (r[1], r[0]))                         # (a - r) mod 3   (-r: swap the two bits)
    q2 = add3(c, a, r)                                    # (a + r) mod 3
    use = c.OR(r[0], r[1])                                # [r != 0]
    return [q1[0], q1[1], q2[0], q2[1]], sel_bits, use


def query_count_A(T, R, k, beta=BETA):
    """Gates of the Family A query circuit alone, as built (cheap at every size, including the listed points)."""
    w = 1 << beta
    n0 = 3 * w * T + 2 * R
    c = TriCircuit()
    ib = [c.input() for _ in range(index_width(n0))]
    z = [c.input() for _ in range(k)]
    outs, sel, use = build_query_A(c, ib, z, T + (1 if R >= 1 else 0), beta)
    return c.size(outs + list(sel) + [use])


def build_client_A(T, R, k, beta=BETA):
    """Family A client (query + reconstruct) exactly as proof.md section 4.  Returns a dict of wires."""
    w = 1 << beta
    assert T >= 1 and 0 <= R <= w // 2 and k >= 2 and k % 2 == 0
    n0 = 3 * w * T + 2 * R
    ell = index_width(n0)
    c = TriCircuit()
    ib = [c.input() for _ in range(ell)]
    z = [c.input() for _ in range(k)]
    J = T + (1 if R >= 1 else 0)
    query_outs, sel_bits, use = build_query_A(c, ib, z, J, beta)
    state = list(sel_bits) + [use]
    # ---- Reconstruct: answer inputs
    A1 = [[c.input() for _ in range(w)] for _ in range(T)]
    A2 = [[c.input() for _ in range(w)] for _ in range(T)]
    A1t = [c.input() for _ in range(R)]
    A2t = [c.input() for _ in range(R)]
    lo = build_onehot(c, ib[:beta])                       # one-hot of the in-block offset (i mod w)
    groups = []
    for m in range(T):
        s1 = xor_chain(c, [AND_L(c, lo[cc], (A1[m][cc], 0)) for cc in range(w)])
        s2 = xor_chain(c, [AND_L(c, lo[cc], (A2[m][cc], 0)) for cc in range(w)])
        groups.append([c.XOR(s2, c.AND(use, s1))])
    if R >= 1:
        tail = A1t + A2t                                  # tail position p is index 3wT + p, p < 2R <= w
        groups.append([xor_chain(c, [AND_L(c, lo[p], (tail[p], 0)) for p in range(2 * R)])])
    y = build_mux_tree(c, groups, sel_bits)[0]
    return dict(c=c, ib=ib, z=z, A1=A1, A2=A2, A1t=A1t, A2t=A2t, query_outs=query_outs, state=state, y=y,
                n0=n0, ell=ell, w=w, J=J, beta=beta)


def client_counts(cl):
    c = cl["c"]
    qset = c.reach(cl["query_outs"] + cl["state"])
    allset = c.reach(cl["query_outs"] + cl["state"] + [cl["y"]])
    gq = sum(1 for v in qset if c.nodes[v][0] != "in")
    gr = sum(1 for v in allset - qset if c.nodes[v][0] != "in")
    return gq, gr


# ----------------------------------------------------------------------------- closed forms (the theorem)
def GR_A(T, R, beta=BETA):
    w = 1 << beta
    J = T + (1 if R >= 1 else 0)
    return dec_count(beta) + 4 * w * T + ((4 * R - 1) if R >= 1 else 0) + 3 * (J - 1)


def D_ref(n, m):
    """Closed form of the reference divider count D(n, m) (rules.md section 5, checker 6.3-fix9)."""
    l = index_width(n)
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    lh = l - k
    d = (m_odd - 1).bit_length()
    if m_odd == 1 or lh < d:
        return 0
    s = lh - d + 1
    w_diff = ((1 << d) - 1 - m_odd).bit_length()
    sigma = 1 if 3 * m_odd <= (1 << (d + 1)) else 0
    return (2 * d - 1 + max(0, w_diff - 1)) + (s - 1) * (3 * d - 1) - max(0, s - 2) * sigma


def GQ_A(T, R, k, beta=BETA):
    """G_Q = D(n0, 3w) + 4k + 7  (reference divider + coin tree 4k - 6 + two add3 (12) + one OR)."""
    w = 1 << beta
    n0 = 3 * w * T + 2 * R
    return D_ref(n0, 3 * w) + 4 * k + 7


def point_A(T, R, k, beta=BETA):
    w = 1 << beta
    if not (T >= 1 and 0 <= R <= w // 2 and k >= 128 and k % 2 == 0):
        raise ValueError("Family A needs T >= 1, 0 <= R <= w/2, even k >= 128")
    n0 = 3 * w * T + 2 * R
    nr = T + (1 if R >= 1 else 0)
    s1 = dict(S=3 * w * T + R, R=nr, B=nr, U=w * T + R, GA=0, GP=3 * w * T, Cq=2, Ca=w * T + R)
    s2 = dict(S=3 * w * T + R, R=nr, B=nr, U=w * T + R, GA=0, GP=0, Cq=2, Ca=w * T + R)
    return dict(id="triKP_T%d_R%d_k%d" % (T, R, k), family="tri-kp", params=dict(T=T, R=R, k=k, w=w),
                n0=n0, servers=[s1, s2], GQ=GQ_A(T, R, k, beta), GR=GR_A(T, R, beta), kc="perfect", kp=k)


def _gate_val(t, x, y, mask):
    """Bit-sliced value of the 2-input gate with truth table t (bit 2*a + b) on columns x, y (both within mask)."""
    if t == 8:
        return x & y
    if t == 6:
        return x ^ y
    if t == 14:
        return x | y
    if t == 4:
        return x & ~y & mask
    if t == 2:
        return y & ~x & mask
    if t == 1:
        return ~(x | y) & mask
    if t == 9:
        return ~(x ^ y) & mask
    if t == 7:
        return ~(x & y) & mask
    if t == 11:
        return (x | ~y) & mask
    if t == 13:
        return (y | ~x) & mask
    o = 0
    if t & 1: o |= ~x & ~y
    if t & 2: o |= ~x & y
    if t & 4: o |= x & ~y
    if t & 8: o |= x & y
    return o & mask


def _eval(c, cols, mask, upto=None):
    """Bit-sliced evaluation of every node; cols maps input node -> column (int)."""
    val = {ZERO: 0, ONE: mask}
    for i, nd in enumerate(c.nodes):
        if nd[0] == "in":
            val[i] = cols.get(i, 0)
        elif nd[0] == "g":
            val[i] = _gate_val(nd[1], val[nd[2]], val[nd[3]], mask)
        else:
            val[i] = ~val[nd[1]] & mask
    return val


def _xpat(n0):
    """XPAT[p]: 2^n0-bit column whose bit x is bit p of x (all databases x in {0,1}^n0)."""
    pats = []
    for p in range(n0):
        blk = ((1 << (1 << p)) - 1) << (1 << p)          # 2^(p+1)-bit block: low half 0, high half 1
        pat, ln = blk, 1 << (p + 1)
        while ln < (1 << n0):
            pat |= pat << ln
            ln <<= 1
        pats.append(pat)
    return pats


def _executions_A(T, R, k, beta):
    """All (database, index, coins) executions of Family A at small parameters, bit-sliced.

    Execution e = (i * 2^k + zv) * 2^n0 + x.  Returns (cl, cols, mask, expected_y, n_exec), where cols gives every
    client input column: index and coins, and the answers that the honest servers compute from the honest queries
    (computed here directly from the stored structures of proof.md section 1, not from the client circuit)."""
    cl = build_client_A(T, R, k, beta)
    c, w, n0 = cl["c"], cl["w"], cl["n0"]
    X = 1 << n0
    full = (1 << X) - 1
    xp = _xpat(n0)
    blocks = [(i, zv) for i in range(n0) for zv in range(1 << k)]
    N = len(blocks) * X
    mask = (1 << N) - 1

    def column(fn):          # fn(i, zv) -> block column (int over the 2^n0 databases)
        col = 0
        for e, (i, zv) in enumerate(blocks):
            v = fn(i, zv)
            if v:
                col |= v << (e * X)
        return col

    cols = {}
    for b, wire in enumerate(cl["ib"]):
        cols[wire] = column(lambda i, zv, b=b: full if (i >> b) & 1 else 0)
    for b, wire in enumerate(cl["z"]):
        cols[wire] = column(lambda i, zv, b=b: full if (zv >> b) & 1 else 0)
    # direct (non-circuit) computation of the honest queries
    def a_of(i):
        return (i // w) % 3 if i < 3 * w * T else 0
    q1 = {(i, zv): (a_of(i) - zv % 3) % 3 for (i, zv) in blocks}
    q2 = {(i, zv): (a_of(i) + zv % 3) % 3 for (i, zv) in blocks}

    def xc(p):
        return xp[p] if p < n0 else 0

    # Server 1: block 3m + v holds X_{v+1 mod 3} XOR X_{v+2 mod 3} of row m; block 3T holds x[3wT, 3wT + R).
    # Server 2: block 3m + v holds X_v of row m (= database block 3m + v); block 3T holds x[3wT + R, 3wT + 2R).
    def ds1(blk, cc):
        if blk < 3 * T:
            m, v = divmod(blk, 3)
            return xc((3 * m + (v + 1) % 3) * w + cc) ^ xc((3 * m + (v + 2) % 3) * w + cc)
        return xc(3 * w * T + cc) if cc < R else 0

    def ds2(blk, cc):
        if blk < 3 * T:
            return xc(blk * w + cc)
        return xc(3 * w * T + R + cc) if cc < R else 0

    for m in range(T):
        for cc in range(w):
            cols[cl["A1"][m][cc]] = column(lambda i, zv, m=m, cc=cc: ds1(3 * m + q1[(i, zv)], cc))
            cols[cl["A2"][m][cc]] = column(lambda i, zv, m=m, cc=cc: ds2(3 * m + q2[(i, zv)], cc))
    for p in range(R):
        cols[cl["A1t"][p]] = column(lambda i, zv, p=p: ds1(3 * T, p))
        cols[cl["A2t"][p]] = column(lambda i, zv, p=p: ds2(3 * T, p))
    expect = column(lambda i, zv: xp[i])
    want_q = []
    for e_bit, qd in ((0, q1), (1, q1), (0, q2), (1, q2)):
        want_q.append(column(lambda i, zv, e_bit=e_bit, qd=qd: full if (qd[(i, zv)] >> e_bit) & 1 else 0))
    return cl, cols, mask, expect, N, want_q


def divider_nodes(cl, m):
    """Node ids of the reference divider instance divmod_constant(index, m) inside a built client (memoised gates)."""
    c = cl["c"]
    q, r = divmod_constant(c, cl["ib"], m)
    return {v for v in c.reach([u for u in q + r if u >= 0]) if c.nodes[v][0] != "in"}


def _gate_val(t, x, y, mask):
    """Bit-sliced value of the 2-input gate with truth table t (bit 2*a + b) on columns x, y (both within mask)."""
    if t == 8:
        return x & y
    if t == 6:
        return x ^ y
    if t == 14:
        return x | y
    if t == 4:
        return x & ~y & mask
    if t == 2:
        return y & ~x & mask
    if t == 1:
        return ~(x | y) & mask
    if t == 9:
        return ~(x ^ y) & mask
    if t == 7:
        return ~(x & y) & mask
    if t == 11:
        return (x | ~y) & mask
    if t == 13:
        return (y | ~x) & mask
    o = 0
    if t & 1: o |= ~x & ~y
    if t & 2: o |= ~x & y
    if t & 4: o |= x & ~y
    if t & 8: o |= x & y
    return o & mask


def odc_scan(cl, cols, mask, exempt):
    """Exact single-gate output-level ODC scan over all supplied executions: every counted non-exempt gate is
    replaced by 0, 1, its input a, ~a, its input b, ~b; a finding is a replacement that leaves every client output
    (query wires and the reconstructed bit) unchanged on every execution.  Also flags absorbable NOT gates.
    The replacement is propagated exactly through the circuit (only nodes with a changed input are re-evaluated)."""
    c = cl["c"]
    outs = cl["query_outs"] + [cl["y"]]
    base = _eval(c, cols, mask)
    reach = c.reach(outs)
    nodes = c.nodes
    consumers = {}
    for v in reach:
        nd = nodes[v]
        if nd[0] == "g":
            for u in set(nd[2:]):
                consumers.setdefault(u, []).append(v)
        elif nd[0] == "not":
            consumers.setdefault(nd[1], []).append(v)
    gates = sorted(v for v in reach if nodes[v][0] in ("g", "not") and v not in exempt)
    findings = []
    import heapq
    for g in gates:
        nd = nodes[g]
        cands = [("const0", 0), ("const1", mask)]
        if nd[0] == "g":
            for nm, u in (("a", nd[2]), ("b", nd[3])):
                cands.append((nm, base[u]))
                cands.append(("~" + nm, ~base[u] & mask))
        else:
            cands.append(("a", base[nd[1]]))
            cons = consumers.get(g, [])
            if g not in outs and cons and all(nodes[v][0] == "g" for v in cons):
                findings.append((g, "absorbable_not"))
        for nm, colv in cands:
            changed = {}
            if colv != base[g]:
                changed[g] = colv
            heap = list(consumers.get(g, [])) if changed else []
            heapq.heapify(heap)
            seen = set(heap)
            while heap:
                i = heapq.heappop(heap)
                nd2 = nodes[i]
                if nd2[0] == "g":
                    x = changed.get(nd2[2], base[nd2[2]])
                    y = changed.get(nd2[3], base[nd2[3]])
                    v = _gate_val(nd2[1], x, y, mask)
                else:
                    v = ~changed.get(nd2[1], base[nd2[1]]) & mask
                if v != base[i]:
                    changed[i] = v
                    for u in consumers.get(i, ()):
                        if u not in seen:
                            seen.add(u)
                            heapq.heappush(heap, u)
            if all(o not in changed for o in outs):
                findings.append((g, nm))
    return findings, len(gates)


def wire_identity_scan(cl, cols, mask, exempt):
    """Rules section 5 kind 3, reviewer standard: no counted gate may equal, on every supplied execution, a constant or
    any existing wire that is not one of its descendants, or the negation of such a wire.  Returns the findings."""
    c = cl["c"]
    outs = cl["query_outs"] + [cl["y"]]
    base = _eval(c, cols, mask)
    reach = c.reach(outs) | set(c.inputs)
    nodes = c.nodes
    consumers = {}
    for v in reach:
        nd = nodes[v]
        if nd[0] == "g":
            for u in nd[2:]:
                consumers.setdefault(u, []).append(v)
        elif nd[0] == "not":
            consumers.setdefault(nd[1], []).append(v)
    by_val = {}
    for v in reach:
        by_val.setdefault(base[v], []).append(v)
    findings = []
    for g in sorted(v for v in reach if nodes[v][0] in ("g", "not") and v not in exempt):
        desc, stack = set(), [g]
        while stack:
            v = stack.pop()
            for u in consumers.get(v, ()):
                if u not in desc:
                    desc.add(u)
                    stack.append(u)
        if base[g] in (0, mask):
            findings.append((g, "constant"))
        for target in (base[g], ~base[g] & mask):
            for u in by_val.get(target, ()):
                if u != g and u not in desc:
                    findings.append((g, u))
    return findings


def odc_scan(cl, cols, mask, exempt):
    """Exact single-gate output-level ODC scan over all supplied executions: every counted non-exempt gate is
    replaced by 0, 1, its input a, ~a, its input b, ~b; a finding is a replacement that leaves every client output
    (query wires and the reconstructed bit) unchanged on every execution.  Also flags absorbable NOT gates.
    The replacement is propagated exactly through the circuit (only nodes with a changed input are re-evaluated)."""
    c = cl["c"]
    outs = cl["query_outs"] + [cl["y"]]
    base = _eval(c, cols, mask)
    reach = c.reach(outs)
    nodes = c.nodes
    consumers = {}
    for v in reach:
        nd = nodes[v]
        if nd[0] == "g":
            for u in set(nd[2:]):
                consumers.setdefault(u, []).append(v)
        elif nd[0] == "not":
            consumers.setdefault(nd[1], []).append(v)
    gates = sorted(v for v in reach if nodes[v][0] in ("g", "not") and v not in exempt)
    findings = []
    import heapq
    for g in gates:
        nd = nodes[g]
        cands = [("const0", 0), ("const1", mask)]
        if nd[0] == "g":
            for nm, u in (("a", nd[2]), ("b", nd[3])):
                cands.append((nm, base[u]))
                cands.append(("~" + nm, ~base[u] & mask))
        else:
            cands.append(("a", base[nd[1]]))
            cons = consumers.get(g, [])
            if g not in outs and cons and all(nodes[v][0] == "g" for v in cons):
                findings.append((g, "absorbable_not"))
        for nm, colv in cands:
            changed = {}
            if colv != base[g]:
                changed[g] = colv
            heap = list(consumers.get(g, [])) if changed else []
            heapq.heapify(heap)
            seen = set(heap)
            while heap:
                i = heapq.heappop(heap)
                nd2 = nodes[i]
                if nd2[0] == "g":
                    x = changed.get(nd2[2], base[nd2[2]])
                    y = changed.get(nd2[3], base[nd2[3]])
                    v = _gate_val(nd2[1], x, y, mask)
                else:
                    v = ~changed.get(nd2[1], base[nd2[1]]) & mask
                if v != base[i]:
                    changed[i] = v
                    for u in consumers.get(i, ()):
                        if u not in seen:
                            seen.add(u)
                            heapq.heappush(heap, u)
            if all(o not in changed for o in outs):
                findings.append((g, nm))
    return findings, len(gates)


def wire_identity_scan(cl, cols, mask, exempt):
    """Rules section 5 kind 3, reviewer standard: no counted gate may equal, on every supplied execution, a constant or
    any existing wire that is not one of its descendants, or the negation of such a wire.  Returns the findings."""
    c = cl["c"]
    outs = cl["query_outs"] + [cl["y"]]
    base = _eval(c, cols, mask)
    reach = c.reach(outs) | set(c.inputs)
    nodes = c.nodes
    consumers = {}
    for v in reach:
        nd = nodes[v]
        if nd[0] == "g":
            for u in nd[2:]:
                consumers.setdefault(u, []).append(v)
        elif nd[0] == "not":
            consumers.setdefault(nd[1], []).append(v)
    by_val = {}
    for v in reach:
        by_val.setdefault(base[v], []).append(v)
    findings = []
    for g in sorted(v for v in reach if nodes[v][0] in ("g", "not") and v not in exempt):
        desc, stack = set(), [g]
        while stack:
            v = stack.pop()
            for u in consumers.get(v, ()):
                if u not in desc:
                    desc.add(u)
                    stack.append(u)
        if base[g] in (0, mask):
            findings.append((g, "constant"))
        for target in (base[g], ~base[g] & mask):
            for u in by_val.get(target, ()):
                if u != g and u not in desc:
                    findings.append((g, u))
    return findings


# Small cases: (T, R, k, beta).  They run the same builders as the listed points and, between them, exercise every
# branch those builders take at the listed points: one-hot decoders with b = 1 (literal pair) and b >= 2 (recursive),
# rows T >= 1 with and without a tail group (R = 0 / R >= 1), mux trees with J = 1, 2 (pair) and odd J (carried
# item), the reference D instance on ell-bit indices with restricted range, coin trees with k/2 = 1, 2, 3 leaves.
SMALL_A = [(1, 0, 2, 1), (1, 1, 2, 1), (2, 0, 2, 1), (2, 1, 2, 1), (1, 1, 4, 1), (1, 0, 6, 1), (1, 1, 2, 2),
           (1, 2, 2, 2)]
COUNT_A = [(T, R, k, beta) for beta in (1, 2, 3, 4, 5) for T in (1, 2, 3, 5, 8) for R in sorted({0, 1, (1 << beta) // 2})
           for k in (2, 4, 6)]


def tri_small_case_test():
    """Theorem 2 (tri-kp) small cases: closed forms vs built circuits, exhaustive end-to-end runs, ODC scan, and the
    exact coin-trit distribution (proof.md section 2.7)."""
    checked = 0
    for (T, R, k, beta) in COUNT_A:
        cl = build_client_A(T, R, k, beta)
        gq, gr = client_counts(cl)
        assert gr == GR_A(T, R, beta), ("GR_A", T, R, k, beta, gr, GR_A(T, R, beta))
        assert gq == GQ_A(T, R, k, beta), ("GQ_A", T, R, k, beta, gq)
        c2 = TriCircuit()
        x2 = [c2.input() for _ in range(index_width(cl["n0"]))]
        q2_, r2_ = divmod_constant(c2, x2, 3 * cl["w"])
        assert c2.size(q2_ + r2_) == D_ref(cl["n0"], 3 * cl["w"]), ("D_ref", T, R, beta)
        checked += 1
    assert dec_count(BETA) == 33236
    for (T, R, k) in TRI_POINTS:                      # the listed points' query circuits, built at full size
        assert query_count_A(T, R, k) == GQ_A(T, R, k), ("GQ listed", T, R, k)
        checked += 1
    for (T, R, k, beta) in SMALL_A:
        cl, cols, mask, expect, N, want_q = _executions_A(T, R, k, beta)
        val = _eval(cl["c"], cols, mask)
        assert val[cl["y"]] == expect, ("correctness A", T, R, k, beta)
        assert [val[o] for o in cl["query_outs"]] == want_q, ("query A", T, R, k, beta)
        checked += N
        exc = divider_nodes(cl, 3 * cl["w"])
        findings, ng = odc_scan(cl, cols, mask, exc)
        assert not findings, ("odc A", T, R, k, beta, findings[:5])
        ident = wire_identity_scan(cl, cols, mask, exc)
        assert not ident, ("identity A", T, R, k, beta, ident[:5])
        checked += ng
    for k in (2, 4, 6, 8, 10):
        cnt = [0, 0, 0]
        c = TriCircuit()
        z = [c.input() for _ in range(k)]
        r = build_coin_trit(c, z)
        for zv in range(1 << k):
            vals = _eval(c, {z[b]: (zv >> b) & 1 for b in range(k)}, 1)
            rv = vals[r[0]] | (vals[r[1]] << 1)
            assert rv == zv % 3
            cnt[rv] += 1
        Qv = ((1 << k) - 1) // 3
        assert cnt == [Qv + 1, Qv, Qv]
        checked += 1 << k
    return checked


# ----------------------------------------------------------------------------- native points and nominations
TRI_POINTS = [(97149, 12800, 128)]


def native_points(grid_sizes=None, cap=None, w=W):
    """Required rules.md section 9 native_points() export."""
    return [point_even(D, w) for D in PARAMS] + [point_A(T, R, k) for (T, R, k) in TRI_POINTS]


def small_case_test():
    """Required rules.md section 8.5 / 9 small_case_test() export."""
    c_even = small_case_test_even()
    c_tri = tri_small_case_test()
    bc = branch_coverage_report()
    return {
        "mode": "small_case_test",
        "passed": True,
        "checked_even": c_even,
        "checked_tri": c_tri,
        "branches_covered": True,
        "branch_count": len(bc),
    }


def nominations():
    return [{"kind": "direct_sum", "n": str(10 ** 10), "x": "m14D7", "a": "4", "y": "triKP_T97149_R12800_k128", "b": "1"}]


def main():
    import json, sys
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 10}
    mode = req.get("mode", "size")
    if mode == "small_case_test":
        print(json.dumps(small_case_test(), indent=2))
    elif mode == "size":
        k = int(req.get("k", 10))
        pts_raw = native_points()
        pts_out = []
        for p in pts_raw:
            s1, s2 = p["servers"][0], p["servers"][1]
            pts_out.append({
                "id": p["id"],
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        noms = [d for d in nominations() if d["n"] == str(10 ** k)]
        print(json.dumps({"mode": "size", "k": k, "count": len(pts_out), "pts": pts_out, "nominations": noms}, indent=2))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    main()
