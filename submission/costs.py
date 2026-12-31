"""Cost script: Even-dimension half-space-plus-overflow FD + K_3 triangle direct-sum PIR (fd-halfspace-even, rules.md rev 6.4).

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

Theorem 2 (tri-xor): For every integer q >= 0 (M = 2^q, B = M * w) and even k >= 128:
    n_0 = 3 * B, S_1 = S_2 = 3 * B, R_j = B_j = M, U_j = C_a,j = B, G_A,j = 0,
    G_P,1 = 3 * B, G_P,2 = 0, C_q,j = 2, G_Q = 5 * k + 9, G_R = 5 * B - 3, kc = p, kp = k.

Headline direct sum at n = 10^10 bits: 4 * m14D7 + 97,150 * tri_q0_k128
  W = 3,245,271,492, S = 10,848,894,976 (1.0849n <= 1.1n), C = 3,245,015,056, L = 16,163,752,729, P = 26,340,884,480.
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


# ----------------------------------------------------------------------------- Theorem 2: tri-xor (q >= 0, even k >= 128)
def add_mod3(c, x, y):
    x0, x1 = x; y0, y1 = y
    s0 = c.XOR(x0, y0); s1 = c.XOR(x1, y1)
    p0 = c.AND(x0, y0); p1 = c.AND(x1, y1)
    t0 = c.ANDN(s0, s1); t1 = c.ANDN(s1, s0)
    return c.OR(t0, p1), c.OR(t1, p0)


def build_tri_query(k):
    assert k >= 2 and k % 2 == 0
    c = Circuit(); t0, t1 = c.input(), c.input(); zs = [c.input() for _ in range(k)]
    cur = [(c.ANDN(zs[2 * j], zs[2 * j + 1]), c.ANDN(zs[2 * j + 1], zs[2 * j])) for j in range(k // 2)]
    while len(cur) > 1:
        nxt = [add_mod3(c, cur[j], cur[j + 1]) if j + 1 < len(cur) else cur[j] for j in range(0, len(cur), 2)]
        cur = nxt
    r0, r1 = cur[0]
    q1 = add_mod3(c, (t0, t1), (r1, r0))
    q2 = add_mod3(c, (t0, t1), (r0, r1))
    use_a1 = c.OR(r0, r1)
    return c, (t0, t1), zs, q1, q2, use_a1


def build_tri_reconstruct(B_len):
    assert B_len >= 1 and (B_len & (B_len - 1)) == 0
    s_bits = (B_len - 1).bit_length()
    c = Circuit(); use_a1 = c.input()
    o_w = [c.input() for _ in range(s_bits)]
    a1_w = [c.input() for _ in range(B_len)]
    a2_w = [c.input() for _ in range(B_len)]
    cur = [c.XOR(a2_w[u], c.AND(use_a1, a1_w[u])) for u in range(B_len)]
    for lv in range(s_bits):
        cur = [c.MUX(o_w[lv], cur[j], cur[j + 1]) for j in range(0, len(cur), 2)]
    return c, use_a1, o_w, a1_w, a2_w, cur[0]


# ----------------------------------------------------------------------------- Bit-sliced ODC & §8.5 verifiers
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


PARAMS = [7]  # Headline: m14D7 (m = 14, D = 7, r = 3), combined 4 * m14D7 + 97,150 * tri_q0_k128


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


def tri_small_case_test():
    trits = [(0, 0), (1, 0), (0, 1)]
    trit_to_int = {tv: idx for idx, tv in enumerate(trits)}
    checked = 0
    for k in (2, 4, 6, 8):
        cq, (t0, t1), zs, q1, q2, use_a1 = build_tri_query(k)
        outs = [q1[0], q1[1], q2[0], q2[1], use_a1]
        assert cq.size(outs) == 5 * k + 9 and cq.count_nots() == 0
        hist_q1 = [[0, 0, 0] for _ in range(3)]; hist_q2 = [[0, 0, 0] for _ in range(3)]
        vecs = []
        for ti, tv in enumerate(trits):
            for zv in range(1 << k):
                zbits = tuple((zv >> bi) & 1 for bi in range(k))
                vecs.append(tv + zbits)
                got = cq.evaluate(list(tv) + list(zbits), outs)
                r = zv % 3; wq1, wq2 = (ti - r) % 3, (ti + r) % 3
                assert trit_to_int[(got[0], got[1])] == wq1 and trit_to_int[(got[2], got[3])] == wq2
                assert got[4] == (1 if r != 0 else 0)
                hist_q1[ti][wq1] += 1; hist_q2[ti][wq2] += 1; checked += 5
        for h in (hist_q1, hist_q2):
            for ta in range(3):
                for tb in range(3):
                    assert sum(abs(h[ta][v] - h[tb][v]) for v in range(3)) == (0 if ta == tb else 2)
        inps = [t0, t1] + zs
        cols = {w: sum((1 << vi) for vi, vec in enumerate(vecs) if vec[bi]) for bi, w in enumerate(inps)}
        checked += _check_odc_domain(cq, outs, cols, len(vecs), check_global=True)
    c128, _, _, q1_128, q2_128, u_128 = build_tri_query(128)
    assert c128.size([q1_128[0], q1_128[1], q2_128[0], q2_128[1], u_128]) == 649
    B_sm = 2
    cr, u_w, o_w, a1_w, a2_w, out_w = build_tri_reconstruct(B_sm)
    assert cr.size([out_w]) == 5 * B_sm - 3 and cr.count_nots() == 0
    cq2, _, _, q1_2, q2_2, ua_2 = build_tri_query(2)
    outs_q2 = [q1_2[0], q1_2[1], q2_2[0], q2_2[1], ua_2]
    honest = set()
    for x_int in range(1 << (3 * B_sm)):
        A = [(x_int >> u) & 1 for u in range(B_sm)]
        B = [(x_int >> (B_sm + u)) & 1 for u in range(B_sm)]
        C = [(x_int >> (2 * B_sm + u)) & 1 for u in range(B_sm)]
        ds1 = [[B[u] ^ C[u] for u in range(B_sm)], [A[u] ^ C[u] for u in range(B_sm)], [A[u] ^ B[u] for u in range(B_sm)]]
        ds2 = [A, B, C]
        for idx in range(3 * B_sm):
            ti, oi = idx // B_sm, idx % B_sm
            for zv in range(4):
                qv = cq2.evaluate(list(trits[ti]) + [(zv >> bi) & 1 for bi in range(2)], outs_q2)
                rec_in = [qv[4], oi] + ds1[qv[0] + 2 * qv[1]] + ds2[qv[2] + 2 * qv[3]]
                assert cr.evaluate(rec_in, [out_w])[0] == ((x_int >> idx) & 1)
                honest.add(tuple(rec_in)); checked += 1
    inps_r = [u_w] + o_w + a1_w + a2_w
    h_list = list(honest)
    cols_r = {w: sum((1 << vi) for vi, vec in enumerate(h_list) if vec[bi]) for bi, w in enumerate(inps_r)}
    checked += _check_odc_domain(cr, [out_w], cols_r, len(h_list), check_global=True)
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


def tri_point(q, k, w=W):
    """Exact native-point record for tri-xor in rules.md §9 representation."""
    assert q >= 0 and k >= 128 and k % 2 == 0
    M = 1 << q; B = M * w; n0 = 3 * B
    s1 = {"S": n0, "R": M, "B": M, "U": B, "GA": 0, "GP": n0, "Cq": 2, "Ca": B}
    s2 = {"S": n0, "R": M, "B": M, "U": B, "GA": 0, "GP": 0, "Cq": 2, "Ca": B}
    return {
        "id": f"tri_q{q}_k{k}",
        "family": "tri-xor",
        "variant": "tri-xor",
        "params": {"q": q, "k": k, "w": w},
        "n0": n0,
        "servers": [s1, s2],
        "GQ": 5 * k + 9,
        "GR": 5 * B - 3,
        "kc": "perfect",
        "kp": k,
    }


def native_points(grid_sizes=None, cap=None, w=W):
    """Required rules.md §9 native_points() export."""
    return [point_even(D, w) for D in PARAMS] + [tri_point(0, 128, w)]


def small_case_test():
    """Required rules.md §8.5/§9 small_case_test() export."""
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
    return [{"kind": "direct_sum", "n": str(10 ** 10), "x": "m14D7", "a": "4", "y": "tri_q0_k128", "b": "97150"}]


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
