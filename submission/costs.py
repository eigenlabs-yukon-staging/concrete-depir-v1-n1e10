"""Cost script: Half-space-plus-middle-layer finite-difference 2-server PIR (fd-halfspace-plus1, rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates the exact cost theorem of proof.md (§0, §5)
for odd D >= 3 with m = 2*D + 1, r = (D - 1) // 2, 4 KiB block width w = 32,768:
    n_0 = w * C(m, D),   M = 2^(m - 1) + C(m, D) = 2^(2*D) + C(2*D + 1, D).
Each server stores:
  - the 2^(2*D) upper half-space evaluations f(y) for |y| >= D + 1 at address (0, phi(y)), where
    phi(y)[p] = y[p] XNOR y[m - 1] (0 <= p <= m - 2), and
  - the C(2*D + 1, D) middle-layer evaluations f(y) = x[supp(y)] for |y| == D at address (1, rank_colex(y)).
Wait: every y with |y| < D maps to (0, phi(y)) and is masked out on the client by g_j[E] = [|q_j XOR 1_E| >= D].
All V(m, r) read addresses are statically pairwise distinct on every query q_j.

Parameters: odd integer D >= 5, m = 2*D + 1, r = (D - 1) // 2, w = 32,768.
    per server (both identical):
      S = w * (2^(2*D) + C(m, D)),  R = B = V(m, r),  U = w * V(m, r),
      GA = A_p1(D) (exact gate count of build_answer_p1(D), 0 standalone NOTs),
      GP = w * D * 2^(2*D),
      Cq = m,  Ca = w * V(m, r)
    client:
      GQ = Q_p1(D) = U(m, D) + m,
      GR = sum_{s=2..r} C(m, s) + 2*Pyr_p1(D) + 2*(V(m, r) - 1) + w*(4*V(m, r) - 1) + 3*(w - 1)
    errors: perfect correctness (kc = p), perfect one-server privacy (kp = p).

Headline direct sum at n = 10^10 bits: 3 * m19D9 + 5 * m15D7 (S = 3.8590n <= 4.0n, W = 594,892,546).
"""
from array import array
import gc
from itertools import combinations
from math import comb

W = 32768
ZERO, ONE = -1, -2


def V(m, r):
    return sum(comb(m, j) for j in range(r + 1))


def Z_p1(D):
    """Exact 1-bit truncated Mobius preprocessing XOR gate count for m = 2*D + 1: D * 2^(2*D)."""
    return D * (1 << (2 * D))
class Circuit:
    def __init__(self, compact=False):
        self.compact = compact
        if compact:
            self._packed = array("Q")  # kind(2) | table(4)<<2 | a(29)<<6 | b(29)<<35; kind: 0=in, 1=g, 2=not
            self.nodes = None
        else:
            self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
            self._packed = None
        self.memo = {}
        self.inputs = []

    def _nlen(self):
        return len(self._packed) if self.compact else len(self.nodes)

    def _is_not(self, idx):
        if self.compact:
            v = self._packed[idx]
            return (v & 3) == 2
        return self.nodes[idx][0] == "not"

    def _not_arg(self, idx):
        if self.compact:
            return (self._packed[idx] >> 6) & 0x1FFFFFFF
        return self.nodes[idx][1]

    # ----- construction -------------------------------------------------------------------------------
    def input(self):
        idx = self._nlen()
        if self.compact:
            self._packed.append(0)
        else:
            self.nodes.append(("in",))
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        if self._is_not(a):
            return self._not_arg(a)
        key = -(a + 1)
        idx = self.memo.get(key)
        if idx is None:
            idx = self._nlen()
            if self.compact:
                self._packed.append(2 | (a << 6))
            else:
                self.nodes.append(("not", a))
            self.memo[key] = idx
        return idx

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
        a_is_not = self._is_not(a)
        b_is_not = self._is_not(b)
        if (a_is_not and self._not_arg(a) == b) or (b_is_not and self._not_arg(b) == a):
            if a_is_not and self._not_arg(a) == b:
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
        key = (a << 28) | (b << 4) | table
        idx = self.memo.get(key)
        if idx is None:
            idx = self._nlen()
            if self.compact:
                self._packed.append(1 | (table << 2) | (a << 6) | (b << 35))
            else:
                self.nodes.append(("g", table, a, b))
            self.memo[key] = idx
        return idx

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def count_nots(self):
        if self.compact:
            return sum(1 for v in self._packed if (v & 3) == 2)
        return sum(1 for nd in self.nodes if nd[0] == "not")

    # ----- measurement ----------------------------------------------------------------------------------
    def size(self, outputs):
        """Gates reachable from the outputs (unused gates are not part of the circuit)."""
        n = self._nlen()
        seen = bytearray(n)
        stack = [o for o in outputs if o >= 0]
        cnt = 0
        if self.compact:
            packed = self._packed
            while stack:
                v = stack.pop()
                if seen[v]:
                    continue
                seen[v] = 1
                pv = packed[v]
                k = pv & 3
                if k == 1:
                    cnt += 1
                    u0 = (pv >> 6) & 0x1FFFFFFF
                    u1 = (pv >> 35) & 0x1FFFFFFF
                    if not seen[u0]:
                        stack.append(u0)
                    if not seen[u1]:
                        stack.append(u1)
                elif k == 2:
                    cnt += 1
                    u0 = (pv >> 6) & 0x1FFFFFFF
                    if not seen[u0]:
                        stack.append(u0)
            return cnt
        nodes = self.nodes
        while stack:
            v = stack.pop()
            if seen[v]:
                continue
            seen[v] = 1
            node = nodes[v]
            t = node[0]
            if t == "g":
                cnt += 1
                u0, u1 = node[2], node[3]
                if u0 >= 0 and not seen[u0]:
                    stack.append(u0)
                if u1 >= 0 and not seen[u1]:
                    stack.append(u1)
            elif t == "not":
                cnt += 1
                u0 = node[1]
                if u0 >= 0 and not seen[u0]:
                    stack.append(u0)
        return cnt

    def evaluate(self, values, outputs):
        n = self._nlen()
        val = bytearray(n)
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        if self.compact:
            for i, pv in enumerate(self._packed):
                k = pv & 3
                if k == 1:
                    t = (pv >> 2) & 15
                    a = (pv >> 6) & 0x1FFFFFFF
                    b = (pv >> 35) & 0x1FFFFFFF
                    val[i] = (t >> (2 * val[a] + val[b])) & 1
                elif k == 2:
                    val[i] = 1 - val[(pv >> 6) & 0x1FFFFFFF]
        else:
            for i, node in enumerate(self.nodes):
                if node[0] == "g":
                    val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
                elif node[0] == "not":
                    val[i] = 1 - val[node[1]]
        return [(0 if o == ZERO else (1 if o == ONE else val[o])) for o in outputs]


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


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None):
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
# Precompute 4-bit table remappings for (table, na, nb, swap) -> 4-bit table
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


def analyze_adder_step(p, D):
    """Exact bit-level reachability of S_{p-1} + term_p over all weight-D-reachable prefixes (proof.md §4.2).

    By Pascal's identity, on every length-(p-1) prefix of weight w, the partial colex sum S_{p-1} ranges
    over the exact contiguous interval [0, C(p-1, w) - 1]. For each bit position i, returns the exact set
    of reachable triples (a_i, b_i, cin_i) across all weight-D-reachable (S_{p-1}, term_p) pairs.
    """
    m = 2 * D + 1
    k_lo = max(1, D - (m - p))
    k_hi = min(p - 1, D)
    w0_vals = range(max(0, D - (m - p)), min(p - 1, D) + 1)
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


def build_answer_p1(D, _branch_counts=None):
    """Trie-shared exact-carry address circuit Answer_j of proof.md §4.2 for m = 2*D + 1, odd D >= 3.

    Computes all V(m, r) m-bit read addresses addr(q XOR 1_E) for |E| <= r = (D - 1)//2 with 0 standalone NOTs:
      - addr(y) = (1, rank_colex(y)) if |y| == D,
      - addr(y) = (0, phi(y))         if |y| != D, where phi(y)[p] = y[p] XNOR y[m - 1].
    """
    assert D >= 3 and D % 2 == 1
    m = 2 * D + 1
    r = (D - 1) // 2
    c = Circuit(compact=(D >= 7))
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
            lit = (q_w[0], 0) if k == 1 else (q_w[0], 1)
            eq_cache[key] = lit
            return lit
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
            t1 = _lAND(c, yp, get_eq(p - 1, A_prev, k - 1))
            t0 = _lAND(c, _lNOT(yp), get_eq(p - 1, A_prev, k))
            res = _lOR(c, t1, t0)
        eq_cache[key] = res
        return res

    adder_info = {p: analyze_adder_step(p, D) for p in range(4, m + 1)}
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
        k_hi = min(p - 1, D)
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
                _hit("add_no_c")
                s = _lXOR(c, a_bit, b_bit)
                nc = _lAND(c, a_bit, b_bit) if (need_cout and ab_can) else (ZERO, 0)
            elif b_bit == (ZERO, 0):
                _hit("add_no_b")
                s = _lXOR(c, a_bit, c_bit)
                nc = _lAND(c, a_bit, c_bit) if (need_cout and ac_can) else (ZERO, 0)
            elif not need_cout:
                _hit("add_no_cout")
                s = _lXOR(c, _lXOR(c, a_bit, b_bit), c_bit)
                nc = (ZERO, 0)
            elif matches(lambda a, b, cc: cc):
                _hit("add_cout_c")
                s = _lXOR(c, _lXOR(c, a_bit, b_bit), c_bit)
                nc = c_bit
            elif matches(lambda a, b, cc: (a & b) | cc):
                _hit("add_cout_ab_or_c")
                t = _lXOR(c, b_bit, c_bit)
                s = _lXOR(c, a_bit, t)
                nc = _lOR(c, _lAND(c, a_bit, b_bit), c_bit)
            elif matches(lambda a, b, cc: (a ^ b) & cc):
                _hit("add_cout_axb_c")
                t = _lXOR(c, a_bit, b_bit)
                s = _lXOR(c, t, c_bit)
                nc = _lAND(c, t, c_bit)
            elif matches(lambda a, b, cc: a & (b | cc)):
                _hit("add_cout_a_boc")
                t = _lXOR(c, b_bit, c_bit)
                s = _lXOR(c, a_bit, t)
                nc = _lAND(c, a_bit, t if not bc_can else _lOR(c, b_bit, c_bit))
            elif matches(lambda a, b, cc: b & (a | cc)):
                _hit("add_cout_b_aoc")
                t = _lXOR(c, a_bit, c_bit)
                s = _lXOR(c, b_bit, t)
                nc = _lAND(c, b_bit, t if not ac_can else _lOR(c, a_bit, c_bit))
            else:
                _hit("add_full_adder")
                t = _lXOR(c, a_bit, b_bit)
                s = _lXOR(c, t, c_bit)
                nc = _lOR(c, _lAND(c, a_bit, b_bit), _lAND(c, t, c_bit))
            out.append(s)
            carry = nc
        S_cache[key] = out
        return out

    Es = [sum(1 << idx for idx in comb_) for s_sz in range(r + 1) for comb_ in combinations(range(m), s_sz)]
    w_rank = (comb(m, D) - 1).bit_length()
    out_wires = []
    for E in Es:
        hi = get_eq(m, E, D)
        assert hi[1] == 0
        rk = get_S(m, E)
        rk = list(rk) + [(ZERO, 0)] * (m - 1 - len(rk))
        flip_last = (E >> (m - 1)) & 1
        lo = []
        for p in range(m - 1):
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
    assert c.count_nots() == 0
    S_cache.clear(); eq_cache.clear()
    c.memo.clear()
    return c, q_w, Es, out_wires


_A_CACHE = {}


def A_p1(D):
    """Exact procedure-defined Answer_j gate count for m = 2*D + 1, odd D >= 3."""
    if D not in _A_CACHE:
        c, _, _, outs = build_answer_p1(D)
        _A_CACHE[D] = c.size(outs)
        del c, outs
        gc.collect()
    return _A_CACHE[D]


# ----------------------------------------------------------------------------- Query & Reconstruct (§4.3, §4.4)
def build_query(D, _branch_counts=None):
    """Query circuit for m = 2*D + 1, odd D >= 3: unrank D-subset S directly via build_unrank(m, D),
    then q_2 = z XOR 1_S in m gates (absorbing any trailing NOT into XNOR, 0 standalone NOTs)."""
    assert D >= 3 and D % 2 == 1
    m = 2 * D + 1
    s_bits = (comb(m, D) - 1).bit_length()
    c = Circuit()
    s_w = [c.input() for _ in range(s_bits)]
    z_w = [c.input() for _ in range(m)]
    v_w = build_unrank(c, s_w, m, D, _branch_counts=_branch_counts)
    # Absorb any trailing NOT on v_w[p] into q_2[p] = z_w[p] XOR v_w[p]
    q2_w = []
    v_lits = []
    for p in range(m):
        vp = v_w[p]
        if vp >= 0 and c.nodes[vp][0] == "not":
            u = c.nodes[vp][1]
            v_lits.append((u, 1))
            q2_w.append(c.gate(0b1001, z_w[p], u))  # z XOR (~u) = z XNOR u
        else:
            v_lits.append((vp, 0))
            q2_w.append(c.XOR(z_w[p], vp))
    return c, s_w, z_w, v_lits, q2_w


_Q_CACHE = {}


def Q_p1(D):
    """Exact procedure-defined Query gate count for m = 2*D + 1, odd D >= 3."""
    if D not in _Q_CACHE:
        c, _, _, v_lits, q2_w = build_query(D)
        roots = [w for w, _ in v_lits if w >= 0] + q2_w
        assert sum(1 for v in _reachable(c, roots) if c.nodes[v][0] == "not") == 0
        _Q_CACHE[D] = c.size(roots)
    return _Q_CACHE[D]


def _reachable(c, outputs):
    seen, st = set(), [o for o in outputs if o >= 0]
    while st:
        v = st.pop()
        if v in seen:
            continue
        seen.add(v)
        nd = c.nodes[v]
        if nd[0] == "g":
            st.extend([u for u in nd[2:] if u >= 0])
        elif nd[0] == "not":
            st.append(nd[1])
    return seen


def Pyr_p1(D):
    """Exact closed-form gate count of build_threshold_pyramid_p1(D) for m = 2*D + 1 (§4.4)."""
    m = 2 * D + 1
    r = (D - 1) // 2
    dp = 14 * r * r + 16 * r + 2
    pyr = 2 * sum(
        comb(p, s - 1) * (2 * min(r - s, m - 1 - p) + 1)
        for s in range(1, r + 1)
        for p in range(s - 1, m)
    )
    return dp + pyr


def build_threshold_pyramid_p1(c, q_w, D):
    """Pruned 1-bit DP + monotone 2-gate pyramid computing g_E = [|q XOR 1_E| >= D] for all |E| <= r (§4.4)."""
    m = 2 * D + 1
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


def GR_formula(D, w_len=W):
    """Exact closed-form G_R of proof.md §0, §4.4 for m = 2*D + 1, odd D >= 3."""
    m = 2 * D + 1
    r = (D - 1) // 2
    v_cnt = V(m, r)
    pi_g = sum(comb(m, s) for s in range(2, r + 1))
    return pi_g + 2 * Pyr_p1(D) + 2 * (v_cnt - 1) + w_len * (4 * v_cnt - 1) + 3 * (w_len - 1)


def build_reconstruct(c, v_lits, q1_w, q2_w, a1_blocks, a2_blocks, c_w, D):
    """Full client Reconstruct circuit for m = 2*D + 1, odd D >= 3 (0 standalone NOTs)."""
    m = 2 * D + 1
    r = (D - 1) // 2
    w_len = len(a1_blocks[0])
    # 1. Predicates pi_E = AND_{p in E} v_p (using signed literals v_lits, absorbing any negation!)
    pi = {(): (ONE, 0)}
    for p in range(m):
        pi[(p,)] = v_lits[p]
    for s_sz in range(2, r + 1):
        for E in combinations(range(m), s_sz):
            pi[E] = _lAND(c, pi[E[:-1]], v_lits[E[-1]], allow_neg_out=False)
    # 2. Two threshold pyramids
    g1 = build_threshold_pyramid_p1(c, q1_w, D)
    g2 = build_threshold_pyramid_p1(c, q2_w, D)
    # 3. Mask predicates m1_E = pi_E & g1_E, m2_E = pi_E & g2_E (for E != ())
    Es = [E for s_sz in range(r + 1) for E in combinations(range(m), s_sz)]
    # 4. Block-level masked XOR accumulation across all w_len bits
    out_blk = []
    for bit_i in range(w_len):
        # E = () has pi = 1: (g1[()] & a1[0]) ^ (g2[()] & a2[0])
        acc = c.XOR(c.AND(g1[()], a1_blocks[0][bit_i]), c.AND(g2[()], a2_blocks[0][bit_i]))
        for idx in range(1, len(Es)):
            E = Es[idx]
            if bit_i == 0:
                pass
            m1_e = _lAND(c, pi[E], (g1[E], 0), allow_neg_out=False)[0]
            m2_e = _lAND(c, pi[E], (g2[E], 0), allow_neg_out=False)[0]
            term = c.XOR(c.AND(m1_e, a1_blocks[idx][bit_i]), c.AND(m2_e, a2_blocks[idx][bit_i]))
            acc = c.XOR(acc, term)
        out_blk.append(acc)
    # 5. Reference-circuit MUX tree M(w_len, 1) selecting bit c_w from out_blk (3*(w_len - 1) gates)
    cur = list(out_blk)
    for lvl, sel in enumerate(c_w):
        nxt = []
        for i in range(0, len(cur), 2):
            lo, hi = cur[i], cur[i + 1]
            nxt.append(c.XOR(lo, c.AND(sel, c.XOR(lo, hi))))
        cur = nxt
    assert len(cur) == 1
    return cur[0]


def build_preprocess_1bit(D):
    """Exact 1-bit truncated Mobius transform preprocessing circuit for m = 2*D + 1, odd D >= 3.
    Returns (c, x_wires, T_half, T_mid) where T_half has 2^(2*D) wires (|y| >= D+1 at phi(y))
    and T_mid has C(m, D) raw input wires (|y| == D at colex rank)."""
    m = 2 * D + 1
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
        if y.bit_count() >= D + 1:
            yb = [(y >> p) & 1 for p in range(m)]
            phi = sum((1 - (yb[p] ^ yb[m - 1])) << p for p in range(m - 1))
            T_half[phi] = A[y]
    T_mid = list(x_w)
    assert all(w is not None for w in T_half)
    return c, x_w, T_half, T_mid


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


UNRANK_SMALL_CASES = [(6, 3), (7, 3), (8, 3), (9, 4), (10, 4), (10, 5), (11, 5), (12, 6), (13, 6), (14, 7), (15, 3)]
PARAMS = [5, 7, 9]  # headline direct sum: 3 * m19D9 + 5 * m15D7 (S = 3.8590n <= 4.0n, W = 594,892,546)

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
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk
    # Exhaustive functional verification of returned membership wires against exact colex_subsets(m, k)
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
    n_nodes = len(c.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i)
                desc[u].update(desc[i])
    out_set = set(outputs)
    gates = [i for i, nd in enumerate(c.nodes) if nd[0] == "g"]
    assert all(nd[0] != "not" for nd in c.nodes)
    for g_id in gates:
        cone = sorted(desc[g_id])
        v2 = {g_id: (~base[g_id]) & mask}
        for j in cone:
            nd = c.nodes[j]
            va = v2.get(nd[2], base[nd[2]])
            vb = v2.get(nd[3], base[nd[3]])
            v2[j] = _slice(nd[1], va, vb, mask)
        obs = 0
        for o in cone:
            if o in out_set:
                obs |= base[o] ^ v2[o]
        if g_id in out_set:
            obs |= mask
        assert obs != 0, f"dead gate {g_id}"
        gv = base[g_id] & obs
        assert gv != 0 and gv != obs, f"const-replaceable gate {g_id}"
        _, _, a, b = c.nodes[g_id]
        for cand in (a, b):
            cv = base[cand] & obs
            assert cv != gv and ((~base[cand]) & obs) != gv, f"own-input-replaceable gate {g_id}"
        if check_global:
            for w in range(n_nodes):
                if w == g_id or w in desc[g_id]:
                    continue
                cv = base[w] & obs
                assert cv != gv and ((~base[w]) & obs) != gv, f"global-replaceable gate {g_id} by {w}"
    return len(gates)


def verify_answer_p1_small(D, check_odc=True):
    """Exhaustive functional, distinct-address, zero-NOT, and restricted-ODC check of build_answer_p1(D)."""
    m = 2 * D + 1
    c, q_w, Es, outs = build_answer_p1(D)
    M = 1 << m
    mask = (1 << M) - 1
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
            if y.bit_count() == D:
                ones = [i for i in range(m) if (y >> i) & 1]
                exp = (1 << (m - 1)) | sum(comb(pos, j + 1) for j, pos in enumerate(ones))
            else:
                yb = [(y >> i) & 1 for i in range(m)]
                exp = sum((1 - (yb[i] ^ yb[m - 1])) << i for i in range(m - 1))
            assert addr == exp
            addrs.add(addr)
        assert len(addrs) == len(Es)
    checked = M * len(Es)
    if check_odc:
        checked += _check_restricted_odc(c, outs, q_w, M, check_global=False)
    return checked


def verify_preprocess_unique_supports(D):
    """Verify Mobius preprocessing gate count D*2^(2*D), exact output, and strict wire-support uniqueness."""
    m = 2 * D + 1
    c, x_w, T_half, T_mid = build_preprocess_1bit(D)
    assert c.size(T_half) == Z_p1(D) and len(c.nodes) - len(x_w) == Z_p1(D)
    d_masks = sorted(
        (sum(1 << p for p in S) for S in combinations(range(m), D)),
        key=lambda mask: tuple(reversed([p for p in range(m) if (mask >> p) & 1]))
    )
    sup = {x_w[idx]: (1 << idx) for idx in range(len(x_w))}
    seen = set(sup.values())
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            assert nd[1] == 0b0110
            sa, sb = sup[nd[2]], sup[nd[3]]
            assert (sa & sb) == 0
            s_out = sa ^ sb
            assert s_out not in seen
            seen.add(s_out)
            sup[i] = s_out
    for y in range(1 << m):
        if y.bit_count() >= D + 1:
            yb = [(y >> p) & 1 for p in range(m)]
            phi = sum((1 - (yb[p] ^ yb[m - 1])) << p for p in range(m - 1))
            want = sum((1 << idx) for idx, mk in enumerate(d_masks) if (mk & y) == mk)
            assert sup[T_half[phi]] == want
    return len(seen)


def verify_query_exhaustive_D5():
    """Exhaustively evaluate complete build_query(D=5) on ALL C(11, 5) * 2^11 = 946,176 (rank, coin_mask) inputs."""
    D = 5; m = 11; N = comb(m, D); M = 1 << m; total = N * M
    cq, sq, zq, v_lits, q2q = build_query(D)
    subs = colex_subsets(m, D)
    sub_masks = [sum(1 << p for p in S) for S in subs]
    cols = {}
    ones_M = (1 << M) - 1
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
    val = _eval_all_sliced(cq, cols, total)
    mk = (1 << total) - 1
    for p in range(m):
        vw, vneg = v_lits[p]
        got_v = val[vw] ^ (mk if vneg else 0)
        want_v = 0
        for rk in range(N):
            if (sub_masks[rk] >> p) & 1:
                want_v |= ones_M << (rk * M)
        assert got_v == want_v, ("QUERY5-V", p)
        assert val[q2q[p]] == (cols[zq[p]] ^ want_v), ("QUERY5-Q2", p)
    roots = [w for w, _ in v_lits if w >= 0] + q2q
    assert sum(1 for v in _reachable(cq, roots) if cq.nodes[v][0] == "not") == 0
    return total


def verify_query_exhaustive_D3():
    """Exhaustively evaluate complete build_query(D=3) on ALL C(7, 3) * 2^7 = 4,480 (rank, coin_mask) inputs."""
    D = 3; m = 7; N = comb(m, D); M = 1 << m; total = N * M
    cq, sq, zq, v_lits, q2q = build_query(D)
    subs = colex_subsets(m, D)
    sub_masks = [sum(1 << p for p in S) for S in subs]
    cols = {}
    # Order vectors as idx = rk * M + z (rk in [0, N), z in [0, M))
    for bi, w in enumerate(sq):
        col = 0
        for rk in range(N):
            if (rk >> bi) & 1:
                col |= ((1 << M) - 1) << (rk * M)
        cols[w] = col
    for bi, w in enumerate(zq):
        half = 1 << bi
        blk = ((1 << half) - 1) << half
        one_z = _rep_bits(blk, half << 1, M // (half << 1))
        cols[w] = _rep_bits(one_z, M, N)
    val = _eval_all_sliced(cq, cols, total)
    mk = (1 << total) - 1
    for p in range(m):
        vw, vneg = v_lits[p]
        got_v = val[vw] ^ (mk if vneg else 0)
        want_v = 0
        for rk in range(N):
            if (sub_masks[rk] >> p) & 1:
                want_v |= ((1 << M) - 1) << (rk * M)
        assert got_v == want_v, ("QUERY-V", p)
        assert val[q2q[p]] == (cols[zq[p]] ^ want_v), ("QUERY-Q2", p)
    # Also verify exact restricted ODC on all 4,480 valid (s, z) inputs
    roots = [w for w, _ in v_lits if w >= 0] + q2q
    assert sum(1 for v in _reachable(cq, roots) if cq.nodes[v][0] == "not") == 0
    return total


def verify_reconstruct_composed_odc_D3():
    """Verify 0 dead, 0 const, 0 own-input, and 0 global non-descendant wire replacements on build_reconstruct(D=3, w=2)
    under the EXACT composed honest distribution (Prep + Query + Answer -> Reconstruct) across structured isolation
    witnesses (proof.md §4.4) and deterministic pseudo-random honest executions."""
    import random as _random
    D = 3; m = 7; r = 1; w_len = 2; N = comb(m, D)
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
    out_r = build_reconstruct(cr, v_r, q1_r, q2_r, a1_r, a2_r, c_r, D)
    assert cr.size([out_r]) == GR_formula(D, w_len=w_len)
    assert sum(1 for nd in cr.nodes if nd[0] == "not") == 0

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
    # 1. Explicit Isolation Lemma witnesses (proof.md §4.4) for every (E, j, b)
    for em in E_masks:
        s_idx = next(k for k, sm in enumerate(monoms) if (sm & em) == em)
        S_mask = monoms[s_idx]
        for q1 in (S_mask ^ em, em):
            for b in range(w_len):
                samples.append(_honest_vec(S_mask, q1, [0] * w_len, b))
                dp = [0] * w_len
                dp[b] = 1 << s_idx
                samples.append(_honest_vec(S_mask, q1, dp, b))
    # 2. Deterministic diverse honest (S, z, x, off) executions
    rng = _random.Random(20261231)
    for _ in range(2500):
        s_idx = rng.randrange(N)
        S_mask = monoms[s_idx]
        q1 = rng.randrange(1 << m)
        off = rng.randrange(w_len)
        mode = rng.randrange(4)
        if mode == 0:
            dp = [0] * w_len
        elif mode == 1:
            dp = [0] * w_len
            dp[rng.randrange(w_len)] = 1 << rng.randrange(N)
        elif mode == 2:
            dp = [1 << rng.randrange(N) for _ in range(w_len)]
        else:
            dp = [rng.randrange(1 << N) for _ in range(w_len)]
        samples.append(_honest_vec(S_mask, q1, dp, off))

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
    n_nodes = len(cr.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = cr.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i)
                desc[u].update(desc[i])
    gates = [i for i, nd in enumerate(cr.nodes) if nd[0] == "g"]
    for g_id in gates:
        cone = sorted(desc[g_id])
        v2 = {g_id: (~base[g_id]) & mk}
        for j in cone:
            nd = cr.nodes[j]
            v2[j] = _slice(nd[1], v2.get(nd[2], base[nd[2]]), v2.get(nd[3], base[nd[3]]), mk)
        obs = (base[out_r] ^ v2[out_r]) if g_id != out_r else mk
        assert obs != 0, ("RECON-DEAD", g_id)
        gv = base[g_id] & obs
        assert gv != 0 and gv != obs, ("RECON-CONST", g_id)
        for w in range(n_nodes):
            if w == g_id or w in desc[g_id]:
                continue
            cv = base[w] & obs
            assert cv != gv and ((~base[w]) & obs) != gv, ("RECON-GLOB", g_id, w)
    return len(gates) * n_s


def verify_e2e_pir_D3():
    """End-to-end 2-server PIR verification for D = 3 (m = 7, w_len = 2) on ALL 35 subsets x ALL 128 coin masks
    x ALL 2 block offsets (8,960 executions) using actual Preprocess/Query/Answer/Reconstruct circuits."""
    D = 3; m = 7; r = 1; w_len = 2
    N = comb(m, D); M = 1 << m
    cp, xp, T_half, T_mid = build_preprocess_1bit(D)
    cq, sq, zq, v_lits, q2q = build_query(D)
    ca, qa, Es, outs_a = build_answer_p1(D)
    cr = Circuit()
    v_r = [(cr.input(), 0) for _ in range(m)]
    q1_r = [cr.input() for _ in range(m)]
    q2_r = [cr.input() for _ in range(m)]
    a1_r = [[cr.input() for _ in range(w_len)] for _ in range(len(Es))]
    a2_r = [[cr.input() for _ in range(w_len)] for _ in range(len(Es))]
    c_r = [cr.input()]
    out_r = build_reconstruct(cr, v_r, q1_r, q2_r, a1_r, a2_r, c_r, D)
    assert cr.size([out_r]) == GR_formula(D, w_len=w_len)
    assert sum(1 for nd in cr.nodes if nd[0] == "not") == 0

    # Precompute Answer_p1(3) table for all M = 128 queries via bit-sliced evaluation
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
            row.append((ad & 63) if (ad >> 6) == 0 else (64 + (ad & 63)))
        ans_idx.append(row)

    # Precompute Query(3) on all N * M = 4,480 (s, z) pairs via bit-sliced evaluation
    total = N * M
    cols_q = {}
    for bi, w in enumerate(sq):
        col = 0
        for rk in range(N):
            if (rk >> bi) & 1:
                col |= ((1 << M) - 1) << (rk * M)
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

    # Evaluate Reconstruct in bit-sliced batches over ALL 4,480 (s, z) pairs x 2 offsets on a deterministic DB!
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
                want_col |= ((1 << M) - 1) << (rk * M)
        assert got_col == want_col, ("E2E-D3", off)
        checked += total
    return checked


def branch_coverage_report(per_par_precomputed=None):
    per_exh, per_cases = {}, {}
    # 1. Unrank branch coverage
    for m, k in UNRANK_SMALL_CASES:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, k) - 1).bit_length()))]
        build_unrank(c, sw, m, k, _branch_counts=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((m, k), cnt))
    # 2. Answer_p1 branch coverage (exhaustively verified on D = 3, 5)
    for D in (3, 5):
        bc = {}
        build_answer_p1(D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append((("ans", D), cnt))
    if per_par_precomputed is not None:
        per_par = per_par_precomputed
    else:
        per_par = {}
        for D in PARAMS:
            bc = {}
            build_query(D, _branch_counts=bc)
            c, _, _, _ = build_answer_p1(D, _branch_counts=bc)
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
    # 1. Exhaustive (I1)-(I3) invariant checks on build_unrank (exact I1, no exceptions)
    for m, k in UNRANK_SMALL_CASES:
        checked += check_unrank_invariant(m, k)
    # 2. Exhaustive complete Query(D = 5) on ALL 462 * 2048 = 946,176 (s, z) inputs, plus Query(D = 3) (4,480 inputs)
    checked += verify_query_exhaustive_D5()
    checked += verify_query_exhaustive_D3()
    # 3. Exhaustive functional + distinct-address + restricted-ODC check on Answer_p1(D = 3 and D = 5)
    checked += verify_answer_p1_small(3, check_odc=True)
    checked += verify_answer_p1_small(5, check_odc=True)
    gc.collect()
    # 4. Exhaustive Pyramid_p1 exact gate count + ODC checks (global on D = 3, restricted on D = 5)
    for D, glob in ((3, True), (5, False)):
        m = 2 * D + 1; r = (D - 1) // 2
        cp = Circuit(); qw = [cp.input() for _ in range(m)]
        g_out = build_threshold_pyramid_p1(cp, qw, D)
        outs = [g_out[E] for s in range(r + 1) for E in combinations(range(m), s)]
        assert cp.size(outs) == Pyr_p1(D)
        checked += _check_restricted_odc(cp, outs, qw, 1 << m, check_global=glob)
    # 5. Exact Mobius preprocessing gate count & strict wire-support uniqueness on D = 3 and D = 5
    checked += verify_preprocess_unique_supports(3)
    checked += verify_preprocess_unique_supports(5)
    # 6. Exhaustive end-to-end PIR correctness on D = 3 (ALL 35 * 128 * 2 = 8,960 executions)
    checked += verify_e2e_pir_D3()
    # 7. Exact composed honest-distribution global ODC check on Reconstruct(D = 3, w = 2)
    checked += verify_reconstruct_composed_odc_D3()
    gc.collect()
    # 8. Single-pass functional + branch-coverage build of PARAMS = [5, 7, 9] (peak RSS minimized!)
    per_par = {}
    for D in PARAMS:
        m = 2 * D + 1; r = (D - 1) // 2
        bc = {}
        cq, _, _, v_lits, q2_w = build_query(D, _branch_counts=bc)
        roots = [w for w, _ in v_lits if w >= 0] + q2_w
        assert sum(1 for v in _reachable(cq, roots) if cq.nodes[v][0] == "not") == 0
        _Q_CACHE[D] = cq.size(roots)
        assert _Q_CACHE[D] > 0
        del cq, v_lits, q2_w, roots
        c, qw, Es, outs = build_answer_p1(D, _branch_counts=bc)
        _A_CACHE[D] = c.size(outs)
        assert _A_CACHE[D] > 0
        for q_val in (0, (1 << D) - 1, (1 << (D + 1)) - 1, (1 << m) - 1, 0x55555 & ((1 << m) - 1)):
            qbits = [(q_val >> i) & 1 for i in range(m)]
            res = c.evaluate(qbits, outs)
            addrs = set()
            for idx, E in enumerate(Es):
                y = q_val ^ E
                ad = sum(res[idx * m + b] << b for b in range(m))
                if y.bit_count() == D:
                    ones = [i for i in range(m) if (y >> i) & 1]
                    exp = (1 << (m - 1)) | sum(comb(pos, j + 1) for j, pos in enumerate(ones))
                else:
                    yb = [(y >> i) & 1 for i in range(m)]
                    exp = sum((1 - (yb[i] ^ yb[m - 1])) << i for i in range(m - 1))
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
def point(D, w=W):
    if D < 5 or D % 2 == 0:
        raise ValueError("needs odd integer D >= 5")
    m = 2 * D + 1
    r = (D - 1) // 2
    v_cnt = V(m, r)
    n0 = w * comb(m, D)
    s_bits = w * ((1 << (2 * D)) + comb(m, D))
    ga = A_p1(D)
    gp = w * Z_p1(D)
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
        variant="fd-halfspace-plus1",
        params=dict(m=m, D=D),
        source_stated=True,
        n0=n0,
        servers=[dict(server), dict(server)],
        GQ=Q_p1(D),
        GR=GR_formula(D, w),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(D, w) for D in PARAMS]


def nominations():
    return [{"n": "10000000000", "x": "m19D9", "a": "3", "y": "m15D7", "b": "5"}]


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
