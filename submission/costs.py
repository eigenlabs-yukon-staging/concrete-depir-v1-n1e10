"""Cost script for Theorem 1 (finite differences, reproduced unchanged from the earlier submission, first part of
this file) and Theorem 2 (tri-kp: triangle pair-XOR scheme with two-level one-hot reconstruction, second part,
see proof.md section 1B and the "Theorem 2" banner below), plus direct-sum nominations (proof.md section 5).
Theorem 2 per server: S = 3wT + R, R = B = T + [R>=1], U = Ca = wT + R, GA = 0, GP = (3wT, 0), Cq = 2;
client GQ = D(n0, 3w) + 4k + 7, GR = Dec(beta) + 4wT + [R>=1](4R - 1) + 3(T + [R>=1] - 1); kc perfect, kp = k.

Original Theorem 1 description:
Cost script: Half-space complement-folded finite-difference two-server PIR (fd-halfspace-4KiB, rules.md rev 6.4).

Standard library only, exact integers, deterministic. For odd D >= 5 and m = 2*D - 1 (r = (D - 1)/2, w = 32768):
  - Because m = 2*D - 1 is odd, exactly 2^(m-1) evaluation points y in {0,1}^m have |y| >= D.
  - The map phi(y) = y_{0..m-2} XOR (~y_{m-1})*1^(m-1) is an exact bijection from {y : |y| >= D} onto {0,1}^(m-1).
  - Both servers store ONLY the 2^(m-1) nonzero blocks (S_j = w * 2^(m-1), half the storage of full-table FD),
    using the exact same subset zeta transform G_P,j = w * Z(m, D) and only G_A,j = 2*(m - 1) server answer gates
    (base_0[p] = q_p XNOR q_{m-1} plus address-feeding NOT gates base_1[p] = NOT(base_0[p]), shared across all
    V(m, r) statically distinct reads).
  - Query unranks S' = [m] \\ S of size D - 1 via build_unrank(m, D - 1) and outputs q_2 = z XNOR 1_{S'}.
  - Reconstruct uses two pruned monotone threshold pyramids (Pyr(D) gates each) to mask |q_j XOR 1_E| >= D.

Parameters: odd integer D >= 5, m = 2*D - 1, r = (D - 1)/2, k = w = 32768 copies.
    n0 = w * C(m, D)
    per server (both identical):
      S = w * 2^(m - 1),  R = B = V(m, r),  U = w * V(m, r),  GA = 2 * (m - 1),
      GP = w * Z(m, D),   Cq = m,  Ca = w * V(m, r)
    client:
      GQ = Q(D)  (build_unrank(m, D - 1) + m XNORs, counted by build_query)
      GR = sum_{s=2..r} C(m, s) + 2*Pyr(D) + 2*(V(m, r) - 1) + w*(4*V(m, r) - 1) + 3*(w - 1)
    errors: perfect correctness, perfect privacy.
"""
from itertools import combinations
from math import comb

W = 32768

def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    """Gates of the subset zeta transform from the degree-D layer (§4.1)."""
    return sum(comb(m - p - 1, t - 1) * (2 ** p - V(p, D - t))
               for p in range(m) for t in range(1, min(D, m - p) + 1))


# ----------------------------------------------------------------------------- query circuit, counted exactly
# Gate-level builder (identical to the challenge's reference builder): any function of at most two input bits
# costs 1; wires, fan-out and constants are free; constants are folded and identical gates merged.
ZERO, ONE = -1, -2          # constant nodes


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
    def ANDN(self, a, b): return self.gate(0b0100, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    # ----- measurement ----------------------------------------------------------------------------------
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
    r5b_fired = False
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
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]


def _and_lit(c, a, b):
    wa, na = a
    wb, nb = b
    tbl = 0
    for x in (0, 1):
        for y in (0, 1):
            if (x ^ na) & (y ^ nb):
                tbl |= 1 << (2 * x + y)
    return (c.gate(tbl, wa, wb), 0)


def build_query(D, _branch_counts=None):
    """Query circuit of proof.md §4.3 for odd D >= 5, m = 2*D - 1:
    inputs rank s (ceil(log2 C(m, D-1)) wires) and coins z (m wires);
    outputs v' = 1_{S'} (|S'| = D - 1, S = [m] \\ S') and q_2 = z XNOR v' = z XOR 1_S."""
    assert D >= 5 and D % 2 == 1
    m = 2 * D - 1
    k = D - 1
    c = Circuit()
    width = max(1, (comb(m, k) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z = [c.input() for _ in range(m)]
    vp = build_unrank(c, s, m, k, _branch_counts=_branch_counts)
    q2 = [
        c.XOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XNOR(zj, vj)
        for zj, vj in zip(z, vp)
    ]
    return c, s, z, vp, q2


_Q = {}


def Q(D):
    if D not in _Q:
        c, _, _, vp, q2 = build_query(D)
        _Q[D] = c.size(q2 + vp)
    return _Q[D]


def build_answer_addr_wires(c, q_w, D):
    """Server Answer_j address precomputation (§4.2):
    base_0[p] = q_p XNOR q_{m-1} (m - 1 two-input XNOR gates) and
    base_1[p] = NOT(base_0[p]) (m - 1 standalone NOT gates feeding ONLY read addresses, explicitly exempt
    under rules.md §5 kind 3). Exact 2*(m - 1) gates; every read address phi(q XOR 1_E) is pure wiring."""
    m = 2 * D - 1
    q_last = q_w[m - 1]
    base_0 = [c.XNOR(q_w[p], q_last) for p in range(m - 1)]
    base_1 = [c.NOT(base_0[p]) for p in range(m - 1)]
    return base_0, base_1


def Pyr(D):
    """Exact closed-form gate count of build_threshold_pyramid(D) (§4.4)."""
    m = 2 * D - 1
    r = (D - 1) // 2
    dp = 14 * r * r + 4 * r
    pyr = 2 * sum(
        comb(p, s - 1) * (2 * min(r - s, m - 1 - p) + 1)
        for s in range(1, r + 1)
        for p in range(s - 1, m)
    )
    return dp + pyr


def build_threshold_pyramid(c, q_w, D):
    """Pruned 1-bit DP + monotone 2-gate pyramid computing g_E = [|q XOR 1_E| >= D] for all |E| <= r (§4.4)."""
    m = 2 * D - 1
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
    """Exact closed-form G_R of proof.md §0, §4.4."""
    m = 2 * D - 1
    r = (D - 1) // 2
    v_cnt = V(m, r)
    pi_g = sum(comb(m, s) for s in range(2, r + 1))
    return pi_g + 2 * Pyr(D) + 2 * (v_cnt - 1) + w_len * (4 * v_cnt - 1) + 3 * (w_len - 1)


def build_reconstruct(c, vp_w, q1_w, q2_w, a1_blocks, a2_blocks, c_w, D):
    """Reconstruction circuit of proof.md §4.4 for odd D >= 5, m = 2*D - 1, w_len copies."""
    m = 2 * D - 1
    r = (D - 1) // 2
    w_len = len(a1_blocks[0])
    pi = {(): (ONE, 0)}
    for p in range(m):
        pi[(p,)] = (vp_w[p], 1)
    for s in range(2, r + 1):
        for E in combinations(range(m), s):
            pi[E] = _and_lit(c, pi[E[:-1]], (vp_w[E[-1]], 1))
    g1 = build_threshold_pyramid(c, q1_w, D)
    g2 = build_threshold_pyramid(c, q2_w, D)
    E_list = [E for s in range(r + 1) for E in combinations(range(m), s)]
    h1, h2 = [], []
    for E in E_list:
        if not E:
            h1.append(g1[E]); h2.append(g2[E])
        else:
            h1.append(_and_lit(c, pi[E], (g1[E], 0))[0])
            h2.append(_and_lit(c, pi[E], (g2[E], 0))[0])
    v_cnt = len(E_list)
    acc = []
    for u in range(w_len):
        val = c.XOR(c.AND(h1[0], a1_blocks[0][u]), c.AND(h2[0], a2_blocks[0][u]))
        for idx in range(1, v_cnt):
            term = c.XOR(c.AND(h1[idx], a1_blocks[idx][u]), c.AND(h2[idx], a2_blocks[idx][u]))
            val = c.XOR(val, term)
        acc.append(val)
    cur = acc
    lvl = 0
    while len(cur) > 1:
        nxt = []
        sel = c_w[lvl]
        for i in range(0, len(cur) - 1, 2):
            d = c.XOR(cur[i], cur[i + 1])
            nxt.append(c.XOR(cur[i], c.AND(sel, d)))
        cur = nxt
        lvl += 1
    return cur[0]


# ----------------------------------------------------------------------------- small-case & branch coverage tests (§8.5)
def _slice(table, x, y, mask):
    out = 0
    if table & 1: out |= ~x & ~y
    if table & 2: out |= ~x & y
    if table & 4: out |= x & ~y
    if table & 8: out |= x & y
    return out & mask


def _eval_sliced(c, cols, outputs, n_vecs):
    mask = (1 << n_vecs) - 1
    val = {ZERO: 0, ONE: mask}
    for w, col in zip(c.inputs, cols):
        val[w] = col
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g": val[i] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not": val[i] = (~val[nd[1]]) & mask
    return [val[o] for o in outputs]


def _rep_bits(val, width, times):
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1: res = (res << cur_w) | cur
        n >>= 1
        if n: cur = (cur << cur_w) | cur; cur_w <<= 1
    return res


def colex_subsets(m, k):
    return sorted(combinations(range(m), k), key=lambda S: tuple(reversed(S)))


UNRANK_SMALL_CASES = [(6, 3), (7, 3), (8, 3), (9, 4), (10, 4), (10, 5), (11, 5), (12, 6), (14, 7), (15, 3)]
PARAMS = [5, 7, 9, 11]   # headline: D = 11 (m = 21, n0 = 11,557,797,888, S = 3.436n, W = 914,096,168)


def branch_coverage_report(cases=UNRANK_SMALL_CASES, target_Ds=None):
    if target_Ds is None:
        target_Ds = PARAMS
    per_exh, per_cases = {}, {}
    for m, k in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, k) - 1).bit_length()))]
        build_unrank(c, sw, m, k, _branch_counts=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((m, k), cnt))
    per_par = {}
    for D in target_Ds:
        bc = {}
        build_query(D, _branch_counts=bc)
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


def verify_pyramid_kind3_D5():
    """Exhaustive functional + global §5 kind-3 non-descendant wire-replacement check on ThresholdPyramid(D=5, m=9)."""
    D = 5; m = 9; r = 2
    c = Circuit()
    qw = [c.input() for _ in range(m)]
    g_out = build_threshold_pyramid(c, qw, D)
    outs = [g_out[E] for s in range(r + 1) for E in combinations(range(m), s)]
    assert c.size(outs) == Pyr(D) and len(c.nodes) - m == Pyr(D)
    M = 1 << m
    full_mask = (1 << M) - 1
    base = {ZERO: 0, ONE: full_mask}
    for bi, w in enumerate(qw):
        base[w] = sum(1 << x for x in range(M) if (x >> bi) & 1)
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g": base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], full_mask)
        elif nd[0] == "not": raise AssertionError("NOT in pyramid")
    for s in range(r + 1):
        for E in combinations(range(m), s):
            emask = sum(1 << p for p in E)
            want = sum(1 << x for x in range(M) if (x ^ emask).bit_count() >= D)
            assert base[g_out[E]] == want
    n_nodes = len(c.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]): desc[u].add(i); desc[u].update(desc[i])
    gates = [i for i, nd in enumerate(c.nodes) if nd[0] != "in"]
    for g_id in gates:
        v2 = dict(base); v2[g_id] = (~base[g_id]) & full_mask
        for i in sorted(desc[g_id]):
            nd = c.nodes[i]
            v2[i] = _slice(nd[1], v2[nd[2]], v2[nd[3]], full_mask)
        obs = 0
        for o in outs:
            if o == g_id or o in desc[g_id]: obs |= base[o] ^ v2[o]
        vg = base[g_id]
        assert (vg & obs) != 0 and ((vg ^ full_mask) & obs) != 0
        for w in range(n_nodes):
            if w != g_id and w not in desc[g_id]:
                assert ((base[w] ^ vg) & obs) != 0, ("pyr_wire_rep", g_id, w)
    return len(gates) * M


def check_unrank_invariant(m, k):
    """Mechanically verify the whole-range simulation invariant (I1)-(I3) of proof.md §4.3
    on EVERY valid rank s in [0, C(m, k)) and EVERY step p = m - 1 .. 0 of build_unrank(m, k)."""
    cap = comb(m, k)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    _ = build_unrank(c, s_wires, m, k, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk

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


def small_case_test():
    """Exhaustively verify unranking, invariants (I1)-(I3), branch coverage, Zeta(2D-1, D), Answer, ThresholdPyramid, Reconstruct, and E2E PIR."""
    branch_coverage_report(UNRANK_SMALL_CASES, PARAMS)
    checked = 0
    # 1. Exhaustive verification of build_unrank AND invariants (I1)-(I3) on all UNRANK_SMALL_CASES
    for m, k in UNRANK_SMALL_CASES:
        checked += check_unrank_invariant(m, k)
        subsets = colex_subsets(m, k)
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, k) - 1).bit_length()))]
        v = build_unrank(c, sw, m, k)
        n_s = len(subsets)
        cols = [sum(1 << sv for sv in range(n_s) if (sv >> bi) & 1) for bi in range(len(sw))]
        outs = _eval_sliced(c, cols, v, n_s)
        for p in range(m):
            want = sum(1 << sv for sv, S in enumerate(subsets) if p in S)
            assert outs[p] == want, ("unrank", m, k, p)
        checked += n_s * m

    # 2. Exhaustive Query verification on D = 5 (m = 9, ALL 126 ranks x ALL 512 coin masks!)
    c5, s5, z5, vp5, q25 = build_query(5)
    assert c5.size(q25 + vp5) == Q(5)
    subs5 = colex_subsets(9, 4)
    blk5 = 512
    ones5 = (1 << blk5) - 1
    z_cols = [int("".join("1" if (zv >> p) & 1 else "0" for zv in range(blk5 - 1, -1, -1)), 2) for p in range(9)]
    z_flip = [ones5 ^ zc for zc in z_cols]
    for off in range(0, len(subs5), 63):
        end = min(len(subs5), off + 63)
        cnt = end - off
        cols = []
        for bi in range(len(s5)):
            col = 0
            for sv in range(end - 1, off - 1, -1):
                col = (col << blk5) | (ones5 if ((sv >> bi) & 1) else 0)
            cols.append(col)
        for p in range(9):
            cols.append(_rep_bits(z_cols[p], blk5, cnt))
        outs = _eval_sliced(c5, cols, vp5 + q25, cnt * blk5)
        for p in range(9):
            w_vp, w_q2 = 0, 0
            for sv in range(end - 1, off - 1, -1):
                in_sp = p in subs5[sv]
                w_vp = (w_vp << blk5) | (ones5 if in_sp else 0)
                w_q2 = (w_q2 << blk5) | (z_cols[p] if in_sp else z_flip[p])
            assert outs[p] == w_vp and outs[9 + p] == w_q2
            checked += 2 * cnt * blk5

    # 3. Verify Zeta(m, D) on {y : |y| >= D}, Answer_j address precomputation, ThresholdPyramid, Reconstruct, E2E PIR at D=5
    for D in (5, 7, 9, 11):
        m = 2 * D - 1
        r = (D - 1) // 2
        ca = Circuit()
        qa = [ca.input() for _ in range(m)]
        b0, b1 = build_answer_addr_wires(ca, qa, D)
        assert ca.size(b0 + b1) == 2 * (m - 1)
        assert sum(1 for nd in ca.nodes if nd[0] == "g") == m - 1
        assert sum(1 for nd in ca.nodes if nd[0] == "not") == m - 1
        # Verify every NOT gate feeds zero two-input gates (address-only)
        not_ids = {idx for idx, nd in enumerate(ca.nodes) if nd[0] == "not"}
        for nd in ca.nodes:
            if nd[0] == "g":
                assert nd[2] not in not_ids and nd[3] not in not_ids
        cp = Circuit()
        qp = [cp.input() for _ in range(m)]
        go = build_threshold_pyramid(cp, qp, D)
        outs_p = [go[E] for s_i in range(r + 1) for E in combinations(range(m), s_i)]
        assert cp.size(outs_p) == Pyr(D) and len(cp.nodes) - m == Pyr(D)
        checked += 1

    # Exact global kind-3 verification of ThresholdPyramid(D=5)
    checked += verify_pyramid_kind3_D5()

    # Exact Zeta count & E2E PIR + Reconstruct gate count on D = 5 (m = 9, w_len = 2)
    D = 5; m = 9; r = 2; w_len = 2
    nonzero = {y for y in range(1 << m) if y.bit_count() == D}
    xor_cnt = 0
    for p in range(m):
        new_nz = set(nonzero)
        for y in range(1 << m):
            if (y >> p) & 1:
                y0 = y ^ (1 << p)
                if y0 in nonzero:
                    if y in nonzero: xor_cnt += 1
                    new_nz.add(y)
        nonzero = new_nz
    assert nonzero == {y for y in range(1 << m) if y.bit_count() >= D} and xor_cnt == Z(m, D)

    E_list = [E for s_i in range(r + 1) for E in combinations(range(m), s_i)]
    v_cnt = len(E_list)
    cr = Circuit()
    vpw = [cr.input() for _ in range(m)]
    q1w = [cr.input() for _ in range(m)]
    q2w = [cr.input() for _ in range(m)]
    a1b = [[cr.input() for _ in range(w_len)] for _ in range(v_cnt)]
    a2b = [[cr.input() for _ in range(w_len)] for _ in range(v_cnt)]
    cw = [cr.input()]
    rec_out = build_reconstruct(cr, vpw, q1w, q2w, a1b, a2b, cw, D)
    assert cr.size([rec_out]) == GR_formula(D, w_len)

    # E2E PIR check at D = 5, m = 9, w_len = 2 across all 126 ranks x 2 copies!
    h = 0x9E3779B97F4A7C15
    S_list = [tuple(p for p in range(m) if p not in Sp) for Sp in subs5]
    db = []
    for _ in range(len(S_list)):
        row = []
        for _ in range(w_len):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            row.append((h >> 63) & 1)
        db.append(row)
    def phi(y):
        msb = (y >> (m - 1)) & 1
        lo = y & ((1 << (m - 1)) - 1)
        return lo if msb else (lo ^ ((1 << (m - 1)) - 1))
    # Build DS[0..255] via subset zeta transform
    tbl = [[0] * w_len for _ in range(1 << m)]
    for idx_s, S in enumerate(S_list):
        tbl[sum(1 << p for p in S)] = list(db[idx_s])
    for p in range(m):
        for y in range(1 << m):
            if (y >> p) & 1:
                y0 = y ^ (1 << p)
                for u in range(w_len): tbl[y][u] ^= tbl[y0][u]
    DS = [None] * (1 << (m - 1))
    for y in range(1 << m):
        if y.bit_count() >= D:
            DS[phi(y)] = tbl[y]
    ca5 = Circuit()
    qa5 = [ca5.input() for _ in range(m)]
    b0_5, b1_5 = build_answer_addr_wires(ca5, qa5, D)
    for sv in range(len(S_list)):
        s_bits = [(sv >> bi) & 1 for bi in range(len(s5))]
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        zv = h & ((1 << m) - 1)
        z_bits = [(zv >> p) & 1 for p in range(m)]
        q_res = c5.evaluate(s_bits + z_bits, vp5 + q25)
        vp_v, q2_v = q_res[:m], q_res[m:]
        def srv_ans(q_bits):
            b0v = ca5.evaluate(q_bits, b0_5)
            b1v = ca5.evaluate(q_bits, b1_5)
            blks = []
            for E in E_list:
                Eset = set(E)
                flip_last = (m - 1) in Eset
                addr = 0
                for p in range(m - 1):
                    use_b1 = (p in Eset) ^ flip_last
                    addr |= (b1v[p] if use_b1 else b0v[p]) << p
                blks.append(DS[addr])
            return blks
        a1_v = srv_ans(z_bits)
        a2_v = srv_ans(q2_v)
        for u in range(w_len):
            rec_in = vp_v + z_bits + q2_v + [b for blk in a1_v for b in blk] + [b for blk in a2_v for b in blk] + [u]
            got = cr.evaluate(rec_in, [rec_out])[0]
            assert got == db[sv][u], ("e2e_D5", sv, u)
            checked += 1

    # 4. Sampled Query functional check on headline D = 11 (m = 21)
    c11, s11, z11, vp11, q211 = build_query(11)
    assert c11.size(q211 + vp11) == Q(11)
    n_ranks_11 = comb(21, 10)
    for sv in [0, 1, 2, 12345, n_ranks_11 // 2, n_ranks_11 - 2, n_ranks_11 - 1]:
        # Reference greedy unrank of (21, 10)
        rem, k_rem, sp = sv, 10, set()
        for p in range(20, -1, -1):
            if k_rem == 0: break
            c_val = comb(p, k_rem)
            if rem >= c_val:
                rem -= c_val; sp.add(p); k_rem -= 1
        s_bits = [(sv >> bi) & 1 for bi in range(len(s11))]
        z_bits = [(sv + p) & 1 for p in range(21)]
        res = c11.evaluate(s_bits + z_bits, vp11 + q211)
        for p in range(21):
            in_sp = 1 if p in sp else 0
            assert res[p] == in_sp and res[21 + p] == (z_bits[p] ^ (1 - in_sp))
        checked += 42
    return checked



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
    c = Circuit()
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
    c = Circuit()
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
        c2 = Circuit()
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
        c = Circuit()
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
def point(D, w=W):
    if D < 5 or D % 2 == 0:
        raise ValueError("needs odd integer D >= 5")
    m = 2 * D - 1
    r = (D - 1) // 2
    n0 = w * comb(m, D)
    v_cnt = V(m, r)
    server = dict(
        S=w * (1 << (m - 1)), R=v_cnt, B=v_cnt, U=w * v_cnt,
        GA=2 * (m - 1), GP=w * Z(m, D), Cq=m, Ca=w * v_cnt,
    )
    return dict(
        id=f"m{m}D{D}", family="finite-differences", variant="fd-halfspace-4KiB",
        params=dict(m=m, D=D), source_stated=True, n0=n0,
        servers=[dict(server), dict(server)],
        GQ=Q(D), GR=GR_formula(D, w), kc="perfect", kp="perfect",
    )


TRI_POINTS = [(45002, 0, 128), (94862, 0, 128)]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(D, w) for D in PARAMS] + [point_A(T, R, k) for (T, R, k) in TRI_POINTS]


def nominations():
    return [{"n": 10 ** 10, "x": "m17D9", "a": 7, "y": "triKP_T45002_R0_k128", "b": 1},
            {"n": 10 ** 10, "x": "m13D7", "a": 12, "y": "triKP_T94862_R0_k128", "b": 1}]


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    req = _json.loads(raw) if raw else {"mode": "size", "k": 10}
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test() + tri_small_case_test()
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
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        noms = [{"n": str(d["n"]), "x": d["x"], "a": str(d["a"]), "y": d["y"], "b": str(d["b"])}
                for d in nominations() if d["n"] == 10 ** k]
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": noms}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
