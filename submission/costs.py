"""Cost script: Half-space complement-folded finite-difference two-server PIR (fd-halfspace-4KiB, rules.md rev 6.4).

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


# ----------------------------------------------------------------------------- tri-xor circuits (Theorem 2)
def add_mod3(c, x, y):
    """Exact 8-gate mod-3 trit adder on valid 2-bit encodings {(0,0)=0, (1,0)=1, (0,1)=2}."""
    x0, x1 = x
    y0, y1 = y
    s0 = c.XOR(x0, y0)
    s1 = c.XOR(x1, y1)
    p0 = c.AND(x0, y0)
    p1 = c.AND(x1, y1)
    t0 = c.ANDN(s0, s1)
    t1 = c.ANDN(s1, s0)
    z0 = c.OR(t0, p1)
    z1 = c.OR(t1, p0)
    return z0, z1


def build_tri_query(k):
    """Query circuit of Theorem 2 for even k >= 2 (exact 5*k + 9 gates, zero standalone NOTs)."""
    assert k >= 2 and k % 2 == 0
    c = Circuit()
    t0, t1 = c.input(), c.input()
    zs = [c.input() for _ in range(k)]
    cur = [(c.ANDN(zs[2 * j], zs[2 * j + 1]), c.ANDN(zs[2 * j + 1], zs[2 * j])) for j in range(k // 2)]
    while len(cur) > 1:
        nxt = []
        for j in range(0, len(cur), 2):
            nxt.append(add_mod3(c, cur[j], cur[j + 1]) if j + 1 < len(cur) else cur[j])
        cur = nxt
    r0, r1 = cur[0]
    q1 = add_mod3(c, (t0, t1), (r1, r0))
    q2 = add_mod3(c, (t0, t1), (r0, r1))
    use_a1 = c.OR(r0, r1)
    return c, (t0, t1), zs, q1, q2, use_a1


def build_mux_tree(c, items, sel_wires):
    cur = list(items)
    lvl = 0
    while len(cur) > 1:
        s = sel_wires[lvl]
        cur = [c.MUX(s, cur[j], cur[j + 1]) if j + 1 < len(cur) else cur[j] for j in range(0, len(cur), 2)]
        lvl += 1
    return cur[0]


def build_tri_reconstruct(B_len):
    assert B_len >= 1 and (B_len & (B_len - 1)) == 0
    s_bits = (B_len - 1).bit_length()
    c = Circuit()
    use_a1 = c.input()
    o_w = [c.input() for _ in range(s_bits)]
    a1_w = [c.input() for _ in range(B_len)]
    a2_w = [c.input() for _ in range(B_len)]
    w_bits = [c.XOR(a2_w[u], c.AND(use_a1, a1_w[u])) for u in range(B_len)]
    out = build_mux_tree(c, w_bits, o_w)
    return c, use_a1, o_w, a1_w, a2_w, out


def _verify_global_kind3_tri(c, outs, inputs, valid_vecs):
    M = len(valid_vecs)
    full = (1 << M) - 1
    base = {w: sum(1 << vi for vi, vec in enumerate(valid_vecs) if vec[bi]) for bi, w in enumerate(inputs)}
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], full)
        elif nd[0] == "not":
            raise AssertionError("NOT in tri-xor")
    n_nodes = len(c.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i); desc[u].update(desc[i])
    gates = [i for i, nd in enumerate(c.nodes) if nd[0] != "in"]
    for g in gates:
        v2 = dict(base); v2[g] = (~base[g]) & full
        for i in sorted(desc[g]):
            nd = c.nodes[i]
            v2[i] = _slice(nd[1], v2[nd[2]], v2[nd[3]], full)
        obs = 0
        for o in outs:
            if o == g or o in desc[g]:
                obs |= base[o] ^ v2[o]
        vg = base[g]
        assert (vg & obs) != 0 and ((vg ^ full) & obs) != 0
        for w in range(n_nodes):
            if w != g and w not in desc[g]:
                assert ((base[w] ^ vg) & obs) != 0
                assert (((base[w] ^ full) ^ vg) & obs) != 0
    return len(gates) * M


def tri_small_case_test():
    trits = [(0, 0), (1, 0), (0, 1)]
    trit_to_int = {tv: idx for idx, tv in enumerate(trits)}
    checked = 0
    for k in (2, 4, 6, 8):
        cq, (t0, t1), zs, q1, q2, use_a1 = build_tri_query(k)
        outs = [q1[0], q1[1], q2[0], q2[1], use_a1]
        assert cq.size(outs) == 5 * k + 9 and all(nd[0] != "not" for nd in cq.nodes)
        hist_q1 = [[0, 0, 0] for _ in range(3)]
        hist_q2 = [[0, 0, 0] for _ in range(3)]
        q_vecs = []
        for ti, tv in enumerate(trits):
            for zv in range(1 << k):
                zbits = tuple((zv >> bi) & 1 for bi in range(k))
                q_vecs.append(tv + zbits)
                got = cq.evaluate(list(tv) + list(zbits), outs)
                r = zv % 3
                wq1, wq2 = (ti - r) % 3, (ti + r) % 3
                assert trit_to_int[(got[0], got[1])] == wq1
                assert trit_to_int[(got[2], got[3])] == wq2
                assert got[4] == (1 if r != 0 else 0)
                hist_q1[ti][wq1] += 1; hist_q2[ti][wq2] += 1
                checked += 5
        for h in (hist_q1, hist_q2):
            for ta in range(3):
                for tb in range(3):
                    assert sum(abs(h[ta][v] - h[tb][v]) for v in range(3)) == (0 if ta == tb else 2)
        checked += _verify_global_kind3_tri(cq, outs, [t0, t1] + zs, q_vecs)
    c128, _, _, q1_128, q2_128, u_128 = build_tri_query(128)
    assert c128.size([q1_128[0], q1_128[1], q2_128[0], q2_128[1], u_128]) == 649
    # E2E PIR on B = 2
    B_sm = 2
    cr, u_w, o_w, a1_w, a2_w, out_w = build_tri_reconstruct(B_sm)
    assert cr.size([out_w]) == 5 * B_sm - 3
    cq2, _, _, q1_2, q2_2, ua_2 = build_tri_query(2)
    outs_q2 = [q1_2[0], q1_2[1], q2_2[0], q2_2[1], ua_2]
    honest_vecs = []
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
                honest_vecs.append(tuple(rec_in))
                checked += 1
    checked += _verify_global_kind3_tri(cr, [out_w], [u_w] + o_w + a1_w + a2_w, list(set(honest_vecs)))
    return checked


# ----------------------------------------------------------------------------- cost theorem (§5)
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


def tri_point(q, k):
    assert q >= 0 and k >= 128 and k % 2 == 0
    M = 1 << q
    B = M * W
    n0 = 3 * B
    s1 = dict(S=n0, R=M, B=M, U=B, GA=0, GP=n0, Cq=2, Ca=B)
    s2 = dict(S=n0, R=M, B=M, U=B, GA=0, GP=0,  Cq=2, Ca=B)
    return dict(
        id=f"tri_q{q}_k{k}", family="triangle-pair-singleton", variant="tri-xor",
        params=dict(q=q, k=k), source_stated=True, n0=n0,
        servers=[s1, s2], GQ=5 * k + 9, GR=5 * B - 3, kc="perfect", kp=k,
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(D, w) for D in PARAMS] + [tri_point(0, 128)]


def nominations():
    return [{"n": 10 ** 10, "x": "m13D7", "a": 12, "y": "tri_q0_k128", "b": 94862}]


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
