"""Cost script: Cyclic-Orbit 2D-Tiled K_{6c}^(3) Woodruff-Yekhanin 2-server PIR (wy-kb3-tile-cyclic, rules.md rev 6.4).

Standard library only, exact integers, deterministic. Combines two verified architectures:
  1. Fermat-factor balanced K-chunk 2D tiling with descending-size power-of-two aligned sub-tables
     (from wy-kb3-tile-flex, 3a4c1f3b), AND
  2. Free Z_{6c} cyclic-orbit 3-subset unranking for Fermat c = 2^{k_exp} + 1 (k_exp >= 3, B = 6*c,
     h = 3*c, q - 1 = 2*c - 1) over all H_ne = C(B, 3) - 2*c = 18*c^2*(2*c - 1) = B * h * (2*c - 1)
     non-equilateral 3-subsets of Z_B (exact rectangle with ZERO holes and ZERO remainder!), replacing
     the serial O(B) colex unranker U(102, 3) = 5,204 gates with a closed-form, zero-NOT, zero-ODC
     cyclic unranking + mixed-radix pipeline (total Query circuit GQ = 8,824 gates vs 12,794 gates!).

Parameters: integer k_exp >= 3 (c = 2^{k_exp} + 1, B = 6*c, h = 3*c, H_ne = 18*c^2*(2*c - 1),
P_pairs = C(B, 2)), Fermat-factor m = 2^{s_m} * d_m >= 4 and b = 2^{s_b} * d_b >= 1 (d_m, d_b in
{1} U {2^k + 1 : k >= 1}), and K >= 1 with g_lo = floor(m / K) >= 2 (Q_G = (m mod K)*2^{g_lo+1} +
(K - (m mod K))*2^{g_lo}), putting eb_eq = (B - 3)*m*b and eb_full = (B - 2)*m*b, subject to
16,384 = w/2 < eb_eq < eb_full <= w = 32,768 (single-block records with 2*eb_eq > w):
    n_0 = H_ne * m^3 * b
    per server (both identical):
      S  = (P_pairs * Q_G^2 - 1) * w + eb_eq,
      R  = B_blk = P_pairs * K^2,
      U  = 3 * H_ne * m * b * K^2,
      GA = B * m * b * ((C(B - 1, 2) - 1) * K^2 - 1),
      GP = 3 * H_ne * m * b * (Q_G - K - m) * (Q_G - K),
      Cq = B * m,
      Ca = B * m * b
    client:
      GQ = GQ_cyclic_tile(k_exp, m, b) (exact reachable gate count of build_query_cyclic_tile)
      GR = 3 * B * m * b + 2 * b - 3
    errors: perfect correctness (kc = p), perfect one-server privacy (kp = p).

Headline point at n = 10^10 bits: c17_m17_b12_K2 (k_exp = 4 [c = 17, B = 102], m = 17, b = 12, K = 2, pad):
  W = 1,095,369,432, S = 99,555,194,425,060, C = 22,542, L = 71,269 (GQ = 8,824, GR = 62,445),
  P = 159,831,451,806,940, W*L = 78,065,884,049,208, W*C = 24,691,817,736,144.
"""
from math import comb

W = 32768
ZERO, ONE = -1, -2
ZERO_L, ONE_L = (ZERO, 0), (ONE, 0)


class Circuit:
    """Unified unbounded-integer gate-level circuit builder (exact for arbitrary node counts >= 0)."""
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
        if a == ZERO: return ONE
        if a == ONE: return ZERO
        if self.op[a] == 16: return self.arg0[a]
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
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1: return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1: return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        a_is_not = (self.op[a] == 16)
        b_is_not = (self.op[b] == 16)
        if (a_is_not and self.arg0[a] == b) or (b_is_not and self.arg0[b] == a):
            if a_is_not and self.arg0[a] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)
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
            self.op.append(table)
            self.arg0.append(a)
            self.arg1.append(b)
            self.memo[key] = idx
        return idx

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)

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
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i in range(len(op)):
            k = op[i]
            if k == 0: continue
            elif k == 16: val[i] = 1 - val[a0[i]]
            else: val[i] = (k >> (2 * val[a0[i]] + val[a1[i]])) & 1
        return [(0 if o == ZERO else (1 if o == ONE else val[o])) for o in outputs]


# ----------------------------------------------------------------------------- signed-literal primitives (0 NOTs)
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
        if va is not None and vb is not None:
            return ONE_L if ((table >> (2 * va + vb)) & 1) else ZERO_L
        if va is not None:
            g0 = (table >> (2 * va + nb)) & 1; g1 = (table >> (2 * va + (1 ^ nb))) & 1
            if g0 == g1: return ONE_L if g0 else ZERO_L
            return (wb, 0) if (g0, g1) == (0, 1) else (wb, 1)
        g0 = (table >> (2 * na + vb)) & 1; g1 = (table >> (2 * (1 ^ na) + vb)) & 1
        if g0 == g1: return ONE_L if g0 else ZERO_L
        return (wa, 0) if (g0, g1) == (0, 1) else (wa, 1)
    if wa == wb:
        g0 = (table >> (2 * na + nb)) & 1; g1 = (table >> (2 * (1 ^ na) + (1 ^ nb))) & 1
        if g0 == g1: return ONE_L if g0 else ZERO_L
        return (wa, 0) if (g0, g1) == (0, 1) else (wa, 1)
    if wa > wb:
        tbl = _TBL_MAP[(table, na, nb, 1)]; wa, wb = wb, wa
    else:
        tbl = _TBL_MAP[(table, na, nb, 0)]
    if tbl == 0: return ZERO_L
    if tbl == 15: return ONE_L
    if tbl == 0b1100: return (wa, 0)
    if tbl == 0b0011: return (wa, 1)
    if tbl == 0b1010: return (wb, 0)
    if tbl == 0b0101: return (wb, 1)
    if allow_neg_out and (tbl & 1):
        return (c.gate(tbl ^ 15, wa, wb), 1)
    return (c.gate(tbl, wa, wb), 0)


def _lAND(c, a, b, allow_neg_out=True): return _lgate(c, 0b1000, a, b, allow_neg_out)
def _lOR(c, a, b, allow_neg_out=True):  return _lgate(c, 0b1110, a, b, allow_neg_out)
def _lXOR(c, a, b, allow_neg_out=True): return _lgate(c, 0b0110, a, b, allow_neg_out)
def _lNOT(a): return (a[0], a[1] ^ 1)


def _lMUX(c, s, a, b, allow_neg_out=True, _hit=None):
    if s == ZERO_L: return a
    if s == ONE_L: return b
    if a == b: return a
    if a == ZERO_L:
        if _hit: _hit("mux_a0")
        return _lAND(c, s, b, allow_neg_out)
    if a == ONE_L:
        if _hit: _hit("mux_a1")
        return _lOR(c, _lNOT(s), b, allow_neg_out)
    if b == ZERO_L:
        if _hit: _hit("mux_b0")
        return _lAND(c, _lNOT(s), a, allow_neg_out)
    if b == ONE_L:
        if _hit: _hit("mux_b1")
        return _lOR(c, s, a, allow_neg_out)
    if a[0] == b[0] and a[1] != b[1]:
        if _hit: _hit("mux_comp")
        return _lXOR(c, a, s, allow_neg_out)
    if _hit: _hit("mux_full")
    return _lXOR(c, a, _lAND(c, s, _lXOR(c, a, b)), allow_neg_out)


def _ladd(c, a, b, width, cin=ZERO_L, need_cout=False, _hit=None):
    out = []; carry = cin
    for i in range(width):
        ai = a[i] if i < len(a) else ZERO_L
        bi = b[i] if i < len(b) else ZERO_L
        last = (i == width - 1) and not need_cout
        if carry == ZERO_L:
            if _hit: _hit("add_c0")
            s = _lXOR(c, ai, bi)
            nc = ZERO_L if last else _lAND(c, ai, bi)
        elif bi == ZERO_L:
            if _hit: _hit("add_b0")
            s = _lXOR(c, ai, carry)
            nc = ZERO_L if last else _lAND(c, ai, carry)
        elif ai == ZERO_L:
            if _hit: _hit("add_a0")
            s = _lXOR(c, bi, carry)
            nc = ZERO_L if last else _lAND(c, bi, carry)
        elif carry == ONE_L:
            if _hit: _hit("add_c1")
            s = _lNOT(_lXOR(c, ai, bi))
            nc = ZERO_L if last else _lOR(c, ai, bi)
        else:
            if _hit: _hit("add_full")
            t = _lXOR(c, ai, bi)
            s = _lXOR(c, t, carry)
            nc = ZERO_L if last else _lOR(c, _lAND(c, ai, bi), _lAND(c, t, carry))
        out.append(s); carry = nc
    return out, carry


def _ladd_const(c, a, const, width, need_cout=False, _hit=None):
    out = []; carry = ZERO_L
    for i in range(width):
        ai = a[i] if i < len(a) else ZERO_L
        kb = (const >> i) & 1
        last = (i == width - 1) and not need_cout
        if carry == ZERO_L:
            if kb == 0:
                if _hit: _hit("addc_c0_k0")
                out.append(ai); carry = ZERO_L
            else:
                if _hit: _hit("addc_c0_k1")
                out.append(_lNOT(ai)); carry = ZERO_L if last else ai
        elif carry == ONE_L:
            if kb == 0:
                if _hit: _hit("addc_c1_k0")
                out.append(_lNOT(ai)); carry = ZERO_L if last else ai
            else:
                if _hit: _hit("addc_c1_k1")
                out.append(ai); carry = ZERO_L if last else ONE_L
        else:
            if kb == 0:
                if _hit: _hit("addc_k0")
                out.append(_lXOR(c, ai, carry))
                carry = ZERO_L if last else _lAND(c, ai, carry)
            else:
                if _hit: _hit("addc_k1")
                out.append(_lNOT(_lXOR(c, ai, carry)))
                carry = ZERO_L if last else _lOR(c, ai, carry)
    return out, carry


def _lconst_sub(c, const, b, width, need_cout=False, _hit=None):
    nb = [_lNOT(b[i] if i < len(b) else ZERO_L) for i in range(width)]
    return _ladd_const(c, nb, (const + 1) & ((1 << width) - 1), width, need_cout=need_cout, _hit=_hit)


def _lge_const(c, a, const, _hit=None):
    w = len(a); neg = (1 << w) - const; carry = ZERO_L
    for i in range(w):
        kb = (neg >> i) & 1
        if carry == ZERO_L:
            carry = a[i] if kb else ZERO_L
        elif carry == ONE_L:
            carry = ONE_L if kb else a[i]
        else:
            if _hit: _hit("ge_k1" if kb else "ge_k0")
            carry = _lOR(c, a[i], carry) if kb else _lAND(c, a[i], carry)
    return carry


def _leq_const(c, a, const):
    res = ONE_L
    for i, bit in enumerate(a):
        b = bit if ((const >> i) & 1) else _lNOT(bit)
        res = _lAND(c, res, b)
    return res


# ----------------------------------------------------------------------------- Fermat-factor & tiling helpers
def _factor_fermat(n):
    """Return (s, d_odd) for Fermat-factor integer n = 2^s * d_odd >= 1 (d_odd == 1 or 2^k + 1)."""
    assert n >= 1
    s = (n & -n).bit_length() - 1
    d = n >> s
    if d != 1:
        dm1 = d - 1
        assert dm1 >= 2 and (dm1 & (dm1 - 1)) == 0, f"not Fermat-factor: {n}"
    return s, d


def chunk_partition(m, K):
    """Balanced K-chunk partition of m into (m mod K) chunks of width floor(m/K)+1 followed by floor(m/K)."""
    assert K >= 1 and m >= 2 * K
    q, r = divmod(m, K)
    return [q + 1] * r + [q] * (K - r)


def QG_formula(m, K):
    return sum(1 << g for g in chunk_partition(m, K))


def H_ne_formula(k_exp):
    """Exact number of non-equilateral 3-subsets of Z_{6c} for c = 2^{k_exp} + 1."""
    cp = (1 << k_exp) + 1
    B = 6 * cp
    H_ne = 18 * cp * cp * (2 * cp - 1)
    assert H_ne == comb(B, 3) - 2 * cp
    return H_ne


# ----------------------------------------------------------------------------- Zero-ODC arithmetic & decoder blocks (§4.2)
def build_divmod_2kp1_lit(c, x_lits, k_exp, max_x, _hit=None):
    """Exact zero-ODC MSB-first restoring divmod(X, 2^{k_exp} + 1) for 0 <= X <= max_x (proof.md §4.2a)."""
    assert k_exp >= 1 and max_x >= 0
    D = (1 << k_exp) + 1
    rem_lits = []; hi_rem = 0; q_lits_msb = []; n = len(x_lits)
    for j in range(n - 1, -1, -1):
        cand_lits = [x_lits[j]] + rem_lits
        hi_cand = min(2 * hi_rem + 1, max_x >> j)
        w_c = hi_cand.bit_length()
        cand_lits = cand_lits[:w_c]
        if hi_cand < D:
            if _hit: _hit("dm_skip_lt_D")
            rem_lits = cand_lits; hi_rem = hi_cand; continue
        if hi_cand < (1 << (k_exp + 1)):
            if _hit: _hit("dm_cmp_narrow")
            m_lo = (hi_cand - (1 << k_exp)).bit_length()
            cur = cand_lits[0]
            for b_i in range(1, m_lo): cur = _lOR(c, cand_lits[b_i], cur)
            q_lit = _lAND(c, cand_lits[k_exp], cur)
        else:
            if _hit: _hit("dm_cmp_wide")
            m_lo = k_exp
            cur = cand_lits[0]
            for b_i in range(1, k_exp): cur = _lOR(c, cand_lits[b_i], cur)
            q_lit = _lOR(c, cand_lits[k_exp + 1], _lAND(c, cand_lits[k_exp], cur))
        q_lits_msb.append(q_lit)
        if hi_cand == D:
            if _hit: _hit("dm_sub_eq_D")
            new_rem = [_lAND(c, cand_lits[0], _lNOT(q_lit))]
            for b_i in range(1, k_exp): new_rem.append(cand_lits[b_i])
            new_rem.append(_lAND(c, cand_lits[k_exp], _lNOT(q_lit)))
            rem_lits = new_rem; hi_rem = D - 1; continue
        new_rem = [_lXOR(c, cand_lits[0], q_lit)]
        if k_exp == 1:
            if _hit: _hit("dm_sub_k1")
            new_rem.append(_lXOR(c, cand_lits[1], _lAND(c, cand_lits[0], q_lit)))
        else:
            need_bk = (j == 0) and (hi_cand >= (1 << (k_exp + 1)))
            max_b = k_exp if need_bk else (m_lo - 1 if hi_cand < (1 << (k_exp + 1)) else k_exp - 1)
            if _hit:
                if need_bk: _hit("dm_sub_final_bk")
                elif hi_cand < (1 << (k_exp + 1)): _hit("dm_sub_narrow_borrow")
                else: _hit("dm_sub_mid_nobk")
            b_in = _lAND(c, _lNOT(cand_lits[0]), q_lit) if max_b >= 1 else None
            for b_i in range(1, k_exp):
                ci = cand_lits[b_i]
                if b_i <= max_b:
                    new_rem.append(_lXOR(c, ci, b_in))
                    if b_i + 1 <= max_b:
                        b_in = _lAND(c, _lNOT(ci), b_in)
                else:
                    new_rem.append(ci)
            if need_bk:
                new_rem.append(_lXOR(c, cand_lits[k_exp], _lXOR(c, q_lit, b_in)))
            else:
                new_rem.append(_lXOR(c, cand_lits[k_exp], q_lit))
        rem_lits = new_rem; hi_rem = D - 1
    return list(reversed(q_lits_msb)), rem_lits


def build_mul3_plus_r_fermat(c, q_bits, r_bits, k_exp, _hit=None):
    """Exact zero-GLOBAL-ODC 3*q + r for q in [0, 2^{k_exp}], r in [0, 2] (k_exp >= 3, proof.md §4.2b)."""
    q_lo = q_bits[:k_exp]; q_hi = q_bits[k_exp]
    r0, r1 = r_bits[0], r_bits[1]
    s0 = _lXOR(c, q_lo[0], r0)
    cin1 = _lOR(c, r1, _lAND(c, q_lo[0], r0))
    hi, _ = _ladd(c, q_lo[1:], q_lo, k_exp + 1, cin=cin1, need_cout=False, _hit=_hit)
    base = [s0] + hi
    return base[:k_exp] + [_lOR(c, base[k_exp], q_hi), _lOR(c, base[k_exp + 1], q_hi)]


def ref_core_6c(x, y, c_param):
    """Reference cyclic rectangle-folding bijection (x, y) in [0, 3c) x [0, 2c-1) -> (d1, d1 + d2)."""
    h = 3 * c_param; y_hi = y >> 1; par = y & 1; k = y_hi + 1
    if x < h - k:
        d1, d2 = y + 1, x + 1
    elif par == 0:
        d1, d2 = h - k, h - x
    elif x > h - k:
        d1, d2 = h - k, k + h - x
    else:
        d1, d2 = 2 * c_param, c_param + k
    return d1, d1 + d2


def ref_cyclic_triple_6c(a, x, y, c_param):
    """Reference cyclic bijection (a, x, y) in [6c] x [3c] x [2c-1] -> ordered triple (u, v, w) in Z_{6c}^3."""
    B = 6 * c_param
    d1, d12 = ref_core_6c(x, y, c_param)
    return a, (a + d1) % B, (a + d12) % B


def build_core_6c_fermat(c, x_bits, y_bits, k_exp, _hit=None):
    """Exact zero-GLOBAL-ODC cyclic gap core (x, y) -> (d1, d12) for c = 2^{k_exp} + 1 (k_exp >= 3, proof.md §4.2b)."""
    assert k_exp >= 3
    cp = (1 << k_exp) + 1; h = 3 * cp; B = 6 * cp
    par = y_bits[0]; y_hi = y_bits[1:]
    # 1. Low k+1 bits of xpk = x + y_hi + 1 and carry c_{k+1} (plus c_k for sub_lo[k])
    xpk_lo_k, c_k = _ladd(c, x_bits[:k_exp], y_hi[:k_exp], k_exp, cin=ONE_L, need_cout=True, _hit=_hit)
    t_k = _lXOR(c, x_bits[k_exp], y_hi[k_exp])
    xpk_k = _lXOR(c, t_k, c_k)
    c_xpk_kp1 = _lOR(c, _lAND(c, x_bits[k_exp], y_hi[k_exp]), _lAND(c, t_k, c_k))
    xpk_low = xpk_lo_k + [xpk_k]

    # 2. ge_h = [xpk >= h] = x[k+1] & (c_{k+1} | [xpk[:k+1] >= 2^k + 3]), and is_hole_ge
    ge_lo = _lge_const(c, xpk_low, (1 << k_exp) + 3, _hit=_hit)
    ge_h = _lAND(c, x_bits[k_exp + 1], _lOR(c, c_xpk_kp1, ge_lo))
    eq_h_ge = _leq_const(c, xpk_low[:k_exp], h & ((1 << k_exp) - 1))
    is_hole_ge = _lAND(c, par, eq_h_ge)

    # 3. y_p1 = y + 1 (k+2 bits) and hk = (h - 1) - y_hi (bit k+1 == 1 identically!)
    y_p1, _ = _ladd_const(c, y_bits, 1, k_exp + 2, _hit=_hit)
    hk_lo, _ = _lconst_sub(c, h - 1, y_hi, k_exp + 1, _hit=_hit)
    hk = hk_lo + [ONE_L]

    # 4. d1 (k + 2 bits)
    c4_d1 = 2 * cp
    d1 = []
    for i in range(k_exp + 2):
        yp1_i = y_p1[i] if i < len(y_p1) else ZERO_L
        c4_i = ONE_L if ((c4_d1 >> i) & 1) else ZERO_L
        d1.append(_lMUX(c, ge_h, yp1_i, _lMUX(c, is_hole_ge, hk[i], c4_i, _hit=_hit), _hit=_hit))

    # 5. d12 (k + 3 bits): Case 1 vs Case 2 & 3+4 with exact shared top-2-bit flip
    d12_c1, _ = _ladd(c, y_p1, x_bits, k_exp + 3, cin=ONE_L, _hit=_hit)
    sub_lo = [_lXOR(c, xpk_low[0], _lAND(c, par, _lNOT(y_hi[0])))]
    for i in range(1, k_exp):
        sub_lo.append(_lMUX(c, par, xpk_low[i], x_bits[i], _hit=_hit))
    sub_lo.append(_lXOR(c, xpk_low[k_exp], _lAND(c, par, c_k)))
    d12_r_lo, _ = _lconst_sub(c, B, sub_lo, k_exp + 1, need_cout=False, _hit=_hit)
    d12_r_msb = _lAND(c, par, _lNOT(d12_r_lo[k_exp]))
    d12_lo = [_lMUX(c, ge_h, d12_c1[i], d12_r_lo[i], _hit=_hit) for i in range(k_exp + 1)]
    flip_hi = _lAND(c, ge_h, _lXOR(c, d12_c1[k_exp + 2], d12_r_msb))
    d12 = d12_lo + [_lXOR(c, d12_c1[k_exp + 1], flip_hi), _lXOR(c, d12_c1[k_exp + 2], flip_hi)]
    return d1, d12


def build_add_mod_B_clean(c, a_bits, d_bits, B, max_d, _hit=None):
    """Exact zero-GLOBAL-ODC (a + d) mod B for a in [0, B - 1], d in [1, max_d], max_d < B (proof.md §4.2b)."""
    w_B = (B - 1).bit_length(); w_s = (B - 1 + max_d).bit_length()
    s, _ = _ladd(c, a_bits, d_bits, w_s, cin=ZERO_L, need_cout=False, _hit=_hit)
    neg_B = (1 << w_s) - B
    carries = []; carry = ZERO_L
    for i in range(w_s):
        carries.append(carry); kb = (neg_B >> i) & 1
        if carry == ZERO_L:
            carry = s[i] if kb else ZERO_L
        elif carry == ONE_L:
            carry = ONE_L if kb else s[i]
        else:
            if _hit: _hit("addmod_k1" if kb else "addmod_k0")
            carry = _lOR(c, s[i], carry) if kb else _lAND(c, s[i], carry)
    ge = carry; out = []
    for i in range(w_B):
        if (max_d - 1) < (1 << i):
            if _hit: _hit("addmod_hi_zero")
            out.append(_lAND(c, _lNOT(ge), s[i]))
        else:
            if _hit: _hit("addmod_sub")
            kb = (neg_B >> i) & 1
            diff = _lNOT(carries[i]) if kb else carries[i]
            out.append(_lXOR(c, s[i], _lAND(c, ge, diff)))
    return out


def build_onehot_gen_clean(c, bits, m, allow_neg_out=False, _hit=None):
    """Exact zero-GLOBAL-ODC balanced split-half one-hot decoder for x in [0, m) (proof.md §4.2b)."""
    if m == 1: return [ONE_L]
    if m == 2: return [_lNOT(bits[0]), bits[0]]
    w = (m - 1).bit_length()
    kL = w // 2; step = 1 << kL; n_hi = (m + step - 1) >> kL
    last_lim = m - (n_hi - 1) * step
    L = build_onehot_gen_clean(c, bits[:kL], step, allow_neg_out=True, _hit=_hit)
    R = build_onehot_gen_clean(c, bits[kL:w], n_hi, allow_neg_out=(allow_neg_out or last_lim > 1), _hit=_hit)
    out = []
    for hi_idx in range(n_hi):
        rv = R[hi_idx]; lim = min(step, m - hi_idx * step)
        if lim == step:
            if _hit: _hit("oh_full_blk")
            for lo_idx in range(step):
                out.append(_lAND(c, L[lo_idx], rv, allow_neg_out=allow_neg_out))
        elif lim == 1:
            if _hit: _hit("oh_rem1")
            out.append(rv)
        else:
            if _hit: _hit("oh_rem_gt1")
            lw = (lim - 1).bit_length()
            def _gated(b_sub, en, cnt):
                if cnt == 1: return [en]
                if cnt == 2:
                    return [_lAND(c, en, _lNOT(b_sub[0]), allow_neg_out=allow_neg_out),
                            _lAND(c, en, b_sub[0], allow_neg_out=allow_neg_out)]
                ws = (cnt - 1).bit_length(); half = 1 << (ws - 1)
                en_lo = _lAND(c, en, _lNOT(b_sub[ws - 1]), allow_neg_out=True)
                en_hi = _lAND(c, en, b_sub[ws - 1], allow_neg_out=(allow_neg_out or (cnt - half) > 1))
                return (_gated(b_sub[:ws - 1], en_lo, half)
                        + _gated(b_sub[:(cnt - half - 1).bit_length()] if cnt - half > 1 else [], en_hi, cnt - half))
            out.extend(_gated(bits[:lw], rv, lim))
    return out


def build_gated_onehot_gen_lit(c, bits, en, m, allow_neg_out=False, _hit=None):
    """Exact zero-GLOBAL-ODC recursive gated one-hot decoder for c in [0, m) (proof.md §4.2c)."""
    if m == 1: return [en]
    if m == 2:
        if _hit: _hit("gdec_m2")
        return [_lAND(c, en, _lNOT(bits[0]), allow_neg_out=allow_neg_out),
                _lAND(c, en, bits[0], allow_neg_out=allow_neg_out)]
    if m & (m - 1) == 0:
        if _hit: _hit("gdec_pow2")
        t = m.bit_length() - 1; kL = t // 2
        L = build_gated_onehot_gen_lit(c, bits[:kL], en, 1 << kL, allow_neg_out=True, _hit=_hit)
        R = build_onehot_gen_clean(c, bits[kL:t], 1 << (t - kL), allow_neg_out=True, _hit=_hit)
        return [_lAND(c, lv, rv, allow_neg_out=allow_neg_out) for rv in R for lv in L]
    if _hit: _hit("gdec_split")
    w = (m - 1).bit_length(); half = 1 << (w - 1); rem = m - half
    en_lo = _lAND(c, en, _lNOT(bits[w - 1]), allow_neg_out=True)
    en_hi = _lAND(c, en, bits[w - 1], allow_neg_out=(allow_neg_out or rem > 1))
    lo = build_gated_onehot_gen_lit(c, bits[:w - 1], en_lo, half, allow_neg_out=allow_neg_out, _hit=_hit)
    hi = build_gated_onehot_gen_lit(c, bits[:(rem - 1).bit_length()] if rem > 1 else [], en_hi, rem, allow_neg_out=allow_neg_out, _hit=_hit)
    return lo + hi


def build_mux_tree_gen(c, wires, sel_w):
    """Exact binary MUX tree for N = len(wires) >= 1 inputs, sel in [0, N) (3*(N - 1) gates, 0 NOTs, proof.md §4.4)."""
    n = len(wires)
    if n == 1: return wires[0]
    k = (n - 1).bit_length(); half = 1 << (k - 1)
    lo = build_mux_tree_gen(c, wires[:half], sel_w[:k - 1])
    hi = build_mux_tree_gen(c, wires[half:], sel_w[:(n - half - 1).bit_length()])
    return c.XOR(lo, c.AND(sel_w[k - 1], c.XOR(lo, hi)))


# ----------------------------------------------------------------------------- Reference index decoder & Query/Preprocess/Answer/Reconstruct
def ref_decode_index(idx, k_exp, m, b):
    """Exact reference mixed-radix index decoding matching build_query_cyclic_tile (proof.md §1.1)."""
    cp = (1 << k_exp) + 1; B = 6 * cp; h = 3 * cp; qm1 = 2 * cp - 1
    s_b, d_b = _factor_fermat(b)
    s_m, d_m = _factor_fermat(m)
    # LSB power-of-two slice: b_lo (s_b), a0 (1), c0_lo (s_m), c1_lo (s_m), c2_lo (s_m)
    cur = idx
    b_lo = cur & ((1 << s_b) - 1); cur >>= s_b
    a0 = cur & 1; cur >>= 1
    c0_lo = cur & ((1 << s_m) - 1); cur >>= s_m
    c1_lo = cur & ((1 << s_m) - 1); cur >>= s_m
    c2_lo = cur & ((1 << s_m) - 1); cur >>= s_m
    # Odd Fermat divisions: d_m x 3 (if > 1), cp x 2, 3 x 2, d_b (if > 1), top = y in [0, 2c - 1)
    if d_m > 1:
        cur, c0_hi = divmod(cur, d_m)
        cur, c1_hi = divmod(cur, d_m)
        cur, c2_hi = divmod(cur, d_m)
    else:
        c0_hi = c1_hi = c2_hi = 0
    cur, a_c = divmod(cur, cp)
    cur, x_c = divmod(cur, cp)
    cur, a_r3 = divmod(cur, 3)
    cur, x_r3 = divmod(cur, 3)
    if d_b > 1:
        y, b_hi = divmod(cur, d_b)
    else:
        y, b_hi = cur, 0
    assert 0 <= y < qm1
    c0 = c0_lo | (c0_hi << s_m)
    c1 = c1_lo | (c1_hi << s_m)
    c2 = c2_lo | (c2_hi << s_m)
    cw = b_lo | (b_hi << s_b)
    a = a0 | ((3 * a_c + a_r3) << 1)
    x = 3 * x_c + x_r3
    u, v, w_v = ref_cyclic_triple_6c(a, x, y, cp)
    return u, v, w_v, c0, c1, c2, cw


def _build_unrank_into(c, idx_w, k_exp, m, b, _branch_counts=None):
    """Shared zero-NOT index-only unranker i in [0, n_0) -> (oh_w, cw_w) (0 coin inputs, proof.md §3.2)."""
    assert k_exp >= 3 and m >= 4 and b >= 1
    cp = (1 << k_exp) + 1; B = 6 * cp; h = 3 * cp; qm1 = 2 * cp - 1
    H_ne = H_ne_formula(k_exp)
    s_b, d_b = _factor_fermat(b)
    s_m, d_m = _factor_fermat(m)
    n0 = H_ne * (m ** 3) * b
    w_m = (m - 1).bit_length()

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    idx_l = [(w, 0) for w in idx_w]

    # 1. Zero-gate LSB power-of-two extraction
    pos = 0
    b_lo = idx_l[pos : pos + s_b]; pos += s_b
    a0 = idx_l[pos]; pos += 1
    c0_lo = idx_l[pos : pos + s_m]; pos += s_m
    c1_lo = idx_l[pos : pos + s_m]; pos += s_m
    c2_lo = idx_l[pos : pos + s_m]; pos += s_m
    cur = idx_l[pos:]; mx = (n0 - 1) >> pos

    # 2. Odd Fermat restoring divisions (0 NOTs, 0 ODCs)
    if d_m > 1:
        k_m = (d_m - 1).bit_length() - 1
        cur, c0_hi = build_divmod_2kp1_lit(c, cur, k_m, mx, _hit=_hit); mx //= d_m
        cur, c1_hi = build_divmod_2kp1_lit(c, cur, k_m, mx, _hit=_hit); mx //= d_m
        cur, c2_hi = build_divmod_2kp1_lit(c, cur, k_m, mx, _hit=_hit); mx //= d_m
    else:
        c0_hi = []; c1_hi = []; c2_hi = []
    cur, a_c = build_divmod_2kp1_lit(c, cur, k_exp, mx, _hit=_hit); mx //= cp
    cur, x_c = build_divmod_2kp1_lit(c, cur, k_exp, mx, _hit=_hit); mx //= cp
    cur, a_r3 = build_divmod_2kp1_lit(c, cur, 1, mx, _hit=_hit); mx //= 3
    cur, x_r3 = build_divmod_2kp1_lit(c, cur, 1, mx, _hit=_hit); mx //= 3
    if d_b > 1:
        k_b = (d_b - 1).bit_length() - 1
        y_bits, b_hi = build_divmod_2kp1_lit(c, cur, k_b, mx, _hit=_hit); mx //= d_b
    else:
        y_bits, b_hi = cur, []
    assert mx == qm1 - 1

    c0 = c0_lo + c0_hi; c1 = c1_lo + c1_hi; c2 = c2_lo + c2_hi
    b_bits = b_lo + b_hi
    a_bits = [a0] + build_mul3_plus_r_fermat(c, a_c, a_r3, k_exp, _hit=_hit)
    x_bits = build_mul3_plus_r_fermat(c, x_c, x_r3, k_exp, _hit=_hit)

    # 3. Cyclic gap core + modular additions + balanced split-half one-hot decoders
    d1, d12 = build_core_6c_fermat(c, x_bits, y_bits, k_exp, _hit=_hit)
    v_bits = build_add_mod_B_clean(c, a_bits, d1, B, h - 1, _hit=_hit)
    w_bits = build_add_mod_B_clean(c, a_bits, d12, B, 4 * cp - 1, _hit=_hit)
    sel0 = build_onehot_gen_clean(c, a_bits, B, allow_neg_out=False, _hit=_hit)
    sel1 = build_onehot_gen_clean(c, v_bits, B, allow_neg_out=False, _hit=_hit)
    sel2 = build_onehot_gen_clean(c, w_bits, B, allow_neg_out=False, _hit=_hit)

    # 4. Per-block coordinate routing + gated one-hot decoding
    d01 = [_lXOR(c, c0[j], c1[j]) for j in range(w_m)]
    d02 = [_lXOR(c, c0[j], c2[j]) for j in range(w_m)]
    oh_w = []
    for blk in range(B):
        en = _lOR(c, _lOR(c, sel0[blk], sel1[blk]), sel2[blk])
        idx_u = [
            _lXOR(c, _lXOR(c, c0[j], _lAND(c, sel1[blk], d01[j])), _lAND(c, sel2[blk], d02[j]))
            for j in range(w_m)
        ]
        lits = build_gated_onehot_gen_lit(c, idx_u, en, m, allow_neg_out=False, _hit=_hit)
        assert all(ng == 0 for _, ng in lits)
        oh_w.extend([w for w, _ in lits])
    cw_w = [w for w, ng in b_bits]
    assert all(ng == 0 for _, ng in b_bits) and c.count_nots() == 0
    return oh_w, cw_w


def build_unrank_cyclic_tile(k_exp, m, b, _branch_counts=None):
    """Procedure-defined index-only Unrank circuit i in [0, n_0) -> (oh_w, cw_w) (0 coin inputs, proof.md §3.2)."""
    n0 = H_ne_formula(k_exp) * (m ** 3) * b
    c = Circuit()
    idx_w = [c.input() for _ in range((n0 - 1).bit_length())]
    oh_w, cw_w = _build_unrank_into(c, idx_w, k_exp, m, b, _branch_counts=_branch_counts)
    return c, idx_w, oh_w, cw_w


def build_query_cyclic_tile(k_exp, m, b, _branch_counts=None):
    """Complete zero-NOT Query circuit = build_unrank_cyclic_tile + disjoint B*m XOR coin-masking layer."""
    cp = (1 << k_exp) + 1; B = 6 * cp; bm = B * m
    n0 = H_ne_formula(k_exp) * (m ** 3) * b
    c = Circuit()
    idx_w = [c.input() for _ in range((n0 - 1).bit_length())]
    u_w = [c.input() for _ in range(bm)]
    oh_w, cw_w = _build_unrank_into(c, idx_w, k_exp, m, b, _branch_counts=_branch_counts)
    q2_w = [c.XOR(u_w[j], oh_w[j]) for j in range(bm)]
    assert c.count_nots() == 0
    return c, idx_w, u_w, oh_w, q2_w, cw_w


_GQ_UNRANK_CACHE = {}


def GQ_unrank_cyclic_tile(k_exp, m, b):
    """Procedure-defined gate count of the index-only circuit build_unrank_cyclic_tile(k_exp, m, b)."""
    key = (k_exp, m, b)
    if key not in _GQ_UNRANK_CACHE:
        c, _, oh_w, cw_w = build_unrank_cyclic_tile(k_exp, m, b)
        assert c.count_nots() == 0
        _GQ_UNRANK_CACHE[key] = c.size(oh_w + cw_w)
    return _GQ_UNRANK_CACHE[key]


def GQ_cyclic_tile(k_exp, m, b):
    """Exact total Query gate count: GQ_unrank(k_exp, m, b) + B*m (disjoint one-time-pad XOR layer, proof.md §3.2)."""
    B = 6 * ((1 << k_exp) + 1)
    return GQ_unrank_cyclic_tile(k_exp, m, b) + B * m


def GA_formula(k_exp, m, b, K):
    B = 6 * ((1 << k_exp) + 1)
    return B * m * b * ((comb(B - 1, 2) - 1) * (K * K) - 1)


def GP_formula(k_exp, m, b, K):
    Q_G = QG_formula(m, K)
    return 3 * H_ne_formula(k_exp) * m * b * (Q_G - K - m) * (Q_G - K)


def GR_formula(k_exp, m, b):
    B = 6 * ((1 << k_exp) + 1)
    return 3 * B * m * b + 2 * b - 3


def is_equilateral_pair(a, bb, c_param):
    """True iff unordered pair {a < bb} in Z_{6c} has cyclic chord distance 2c (belongs to an equilateral triple)."""
    return (bb - a) == 2 * c_param or (bb - a) == 4 * c_param


def subtable_layout_offsets(k_exp, m, K):
    """Descending-size power-of-two aligned sub-table layout with an equilateral-chord pair placed LAST
    in the final smallest (g_lo, g_lo) tier (0 addressing gates, final record length eb_eq = (B - 3)*m*b)."""
    cp = (1 << k_exp) + 1; B = 6 * cp; widths = chunk_partition(m, K)
    pairs = [(a, bb) for a in range(B) for bb in range(a + 1, B)]
    P_pairs = len(pairs); assert P_pairs == comb(B, 2)
    # Put non-equilateral pairs BEFORE equilateral pairs within each size tier so the very last sub-table
    # in the smallest tier is guaranteed to be an equilateral-chord pair (record length eb_eq)!
    entries = []
    for ca in range(K):
        for cb in range(K):
            exp = widths[ca] + widths[cb]
            for pi, (a, bb) in enumerate(pairs):
                eq_flag = 1 if is_equilateral_pair(a, bb, cp) else 0
                entries.append((-exp, eq_flag, pi, ca, cb, 1 << exp))
    entries.sort()
    assert entries[-1][1] == 1  # Last sub-table is an equilateral-chord pair!
    offsets = {}
    cur = 0
    for _, eq_flag, pi, ca, cb, sz in entries:
        assert cur % sz == 0, f"misaligned subtable ({pi},{ca},{cb}): cur={cur} sz={sz}"
        offsets[(pi, ca, cb)] = (cur, sz, eq_flag)
        cur += sz
    Q_G = QG_formula(m, K)
    assert cur == P_pairs * Q_G * Q_G
    return offsets, cur


def build_preprocess_triple_flex(c, x_wires, m, K):
    """Shared-1D / disjoint-2D per-(triple, word_bit) preprocessing circuit (proof.md §4.1).
    Exact gate count: 3 * m * (Q_G - K - m) * (Q_G - K)."""
    widths = chunk_partition(m, K)
    starts = []; acc = 0
    for gw in widths: starts.append(acc); acc += gw
    cm_all = [(ch, mk) for ch, gw in enumerate(widths) for mk in range(1, 1 << gw)]

    def x_at(i0, i1, i2): return x_wires[(i0 * m + i1) * m + i2]

    L0, L1, L2 = {}, {}, {}
    for ch, gw in enumerate(widths):
        st = starts[ch]
        w_ge2 = [mk for mk in range(1, 1 << gw) if mk.bit_count() >= 2]
        for i1 in range(m):
            for i2 in range(m):
                for off in range(gw): L0[(ch, 1 << off, i1, i2)] = x_at(st + off, i1, i2)
                for mk in w_ge2:
                    lsb = mk & -mk
                    L0[(ch, mk, i1, i2)] = c.XOR(L0[(ch, mk ^ lsb, i1, i2)], L0[(ch, lsb, i1, i2)])
        for i0 in range(m):
            for i2 in range(m):
                for off in range(gw): L1[(ch, 1 << off, i0, i2)] = x_at(i0, st + off, i2)
                for mk in w_ge2:
                    lsb = mk & -mk
                    L1[(ch, mk, i0, i2)] = c.XOR(L1[(ch, mk ^ lsb, i0, i2)], L1[(ch, lsb, i0, i2)])
        for i0 in range(m):
            for i1 in range(m):
                for off in range(gw): L2[(ch, 1 << off, i0, i1)] = x_at(i0, i1, st + off)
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
    """Server Answer_j XOR accumulation circuit: exact B*m*b*((C(B - 1, 2) - 1)*K^2 - 1) XOR gates."""
    n_terms = (comb(B - 1, 2) - 1) * (K * K)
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
    """Client Reconstruct circuit: exact 3*B*m*b + 2*b - 3 gates (0 standalone NOTs, proof.md §4.4)."""
    bm = len(oh_w)
    assert len(a1_w) == bm * b and len(a2_w) == bm * b
    word_bits = []
    for j in range(b):
        acc = c.AND(oh_w[0], c.XOR(a1_w[j], a2_w[j]))
        for q in range(1, bm):
            acc = c.XOR(acc, c.AND(oh_w[q], c.XOR(a1_w[q * b + j], a2_w[q * b + j])))
        word_bits.append(acc)
    return build_mux_tree_gen(c, word_bits, cw_w)


# ----------------------------------------------------------------------------- Bit-sliced ODC & §8.5 verifiers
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


def _check_odc_domain(c, outs, cols, N, check_global=True):
    """Exact bit-sliced ODC check over N domain points (memory-bounded fanout + per-gate BFS)."""
    val = _eval_all_sliced(c, cols, N)
    mask = (1 << N) - 1
    op, a0, a1 = c.op, c.arg0, c.arg1
    n_nodes = len(op)
    fanout = [[] for _ in range(n_nodes)]
    for i in range(n_nodes):
        if 1 <= op[i] <= 15:
            fanout[a0[i]].append(i); fanout[a1[i]].append(i)
    out_set = set(outs)
    seen = set(); st = list(outs)
    while st:
        u = st.pop()
        if u not in seen and u >= 0:
            seen.add(u)
            if 1 <= op[u] <= 15:
                st.append(a0[u]); st.append(a1[u])
    gates = sorted(u for u in seen if 1 <= op[u] <= 15)
    assert c.count_nots() == 0
    for g_id in gates:
        cone_set = set(); st = list(fanout[g_id])
        while st:
            u = st.pop()
            if u not in cone_set and u in seen:
                cone_set.add(u); st.extend(fanout[u])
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
        assert gv != 0 and gv != obs, f"const-replaceable gate {g_id}"
        for cand in (a0[g_id], a1[g_id]):
            cv = val[cand] & obs
            assert cv != gv and ((~val[cand]) & obs) != gv, f"own-input-replaceable gate {g_id}"
        if check_global:
            for w in seen:
                if w == g_id or w in cone_set: continue
                cv = val[w] & obs
                assert cv != gv and ((~val[w]) & obs) != gv, f"global-replaceable gate {g_id} by {w}"
    return len(gates)


PARAMS = [(4, 17, 12, 2)]  # Headline: c17_m17_b12_K2 (c=17, B=102, m=17, b=12, K=2)


def verify_submodules_exhaustive_global_odc():
    """Exhaustive functional + FULL GLOBAL ODC checks on EVERY Query sub-module for k_exp = 3 (B=54) and 4 (B=102)."""
    total = 0
    for k_exp in (3, 4):
        cp = (1 << k_exp) + 1; h = 3 * cp; B = 6 * cp; qm1 = 2 * cp - 1
        # 1. mul3_plus_r_fermat
        c = Circuit(); qw = [c.input() for _ in range(k_exp + 1)]; rw = [c.input() for _ in range(2)]
        res = build_mul3_plus_r_fermat(c, [(w, 0) for w in qw], [(w, 0) for w in rw], k_exp)
        outs = [w for w, _ in res if w >= 0]
        pairs = [(q, r) for q in range(cp) for r in range(3)]
        cols = {w: 0 for w in qw + rw}
        for idx_i, (qv, rv) in enumerate(pairs):
            for bi, w in enumerate(qw):
                if (qv >> bi) & 1: cols[w] |= (1 << idx_i)
            for bi, w in enumerate(rw):
                if (rv >> bi) & 1: cols[w] |= (1 << idx_i)
        val = _eval_all_sliced(c, cols, len(pairs))
        for idx_i, (qv, rv) in enumerate(pairs):
            got = sum((((val[w] >> idx_i) & 1) ^ ng) << i for i, (w, ng) in enumerate(res))
            assert got == 3 * qv + rv
        total += _check_odc_domain(c, outs, cols, len(pairs), check_global=True)

        # 2. build_core_6c_fermat
        c = Circuit(); xw = [c.input() for _ in range(k_exp + 2)]; yw = [c.input() for _ in range(k_exp + 2)]
        d1, d12 = build_core_6c_fermat(c, [(w, 0) for w in xw], [(w, 0) for w in yw], k_exp)
        outs = [w for w, _ in (d1 + d12) if w >= 0]
        N = h * qm1
        cols = {w: 0 for w in xw + yw}
        for idx_i, (xv, yv) in enumerate([(x_, y_) for y_ in range(qm1) for x_ in range(h)]):
            for bi, w in enumerate(xw):
                if (xv >> bi) & 1: cols[w] |= (1 << idx_i)
            for bi, w in enumerate(yw):
                if (yv >> bi) & 1: cols[w] |= (1 << idx_i)
        val = _eval_all_sliced(c, cols, N)
        for idx_i, (xv, yv) in enumerate([(x_, y_) for y_ in range(qm1) for x_ in range(h)]):
            r1, r12 = ref_core_6c(xv, yv, cp)
            g1 = sum((((val[w] >> idx_i) & 1) ^ ng if w >= 0 else ((1 if w == ONE else 0) ^ ng)) << i for i, (w, ng) in enumerate(d1))
            g12 = sum((((val[w] >> idx_i) & 1) ^ ng if w >= 0 else ((1 if w == ONE else 0) ^ ng)) << i for i, (w, ng) in enumerate(d12))
            assert (g1, g12) == (r1, r12)
        total += _check_odc_domain(c, outs, cols, N, check_global=True)

        # 3. build_add_mod_B_clean (both d1 and d12)
        for d_lo, d_hi in ((1, h - 1), (2, 4 * cp - 1)):
            w_B = (B - 1).bit_length(); w_d = d_hi.bit_length()
            c = Circuit(); aw = [c.input() for _ in range(w_B)]; dw = [c.input() for _ in range(w_d)]
            res = build_add_mod_B_clean(c, [(w, 0) for w in aw], [(w, 0) for w in dw], B, d_hi)
            outs = [w for w, _ in res if w >= 0]
            pairs = [(a, d) for a in range(B) for d in range(d_lo, d_hi + 1)]
            cols = {w: 0 for w in aw + dw}
            for idx_i, (av, dv) in enumerate(pairs):
                for bi, w in enumerate(aw):
                    if (av >> bi) & 1: cols[w] |= (1 << idx_i)
                for bi, w in enumerate(dw):
                    if (dv >> bi) & 1: cols[w] |= (1 << idx_i)
            val = _eval_all_sliced(c, cols, len(pairs))
            for idx_i, (av, dv) in enumerate(pairs):
                got = sum((((val[w] >> idx_i) & 1) ^ ng) << i for i, (w, ng) in enumerate(res))
                assert got == (av + dv) % B
            total += _check_odc_domain(c, outs, cols, len(pairs), check_global=True)

        # 4. build_onehot_gen_clean(B)
        w_B = (B - 1).bit_length()
        c = Circuit(); bw = [c.input() for _ in range(w_B)]
        res = build_onehot_gen_clean(c, [(w, 0) for w in bw], B, allow_neg_out=False)
        outs = [w for w, _ in res if w >= 0]
        assert all(ng == 0 for _, ng in res)
        cols = {w: sum((1 << x) for x in range(B) if (x >> bi) & 1) for bi, w in enumerate(bw)}
        val = _eval_all_sliced(c, cols, B)
        for x in range(B):
            for j in range(B):
                assert ((val[res[j][0]] >> x) & 1) == (1 if j == x else 0)
        total += _check_odc_domain(c, outs, cols, B, check_global=True)

    # 5. build_divmod_2kp1_lit exhaustive checks across all branches (D = 3, 5, 9, 17)
    for k_d, max_x in ((1, 3), (1, 11), (1, 29), (2, 5), (2, 6), (2, 17), (3, 9), (3, 10), (3, 35), (4, 17), (4, 18), (4, 100)):
        D = (1 << k_d) + 1; N = max_x + 1; w_x = max_x.bit_length()
        c = Circuit(); xw = [c.input() for _ in range(w_x)]
        ql, rl = build_divmod_2kp1_lit(c, [(w, 0) for w in xw], k_d, max_x)
        outs = [w for w, _ in (ql + rl) if w >= 0]
        cols = {w: sum((1 << x) for x in range(N) if (x >> bi) & 1) for bi, w in enumerate(xw)}
        val = _eval_all_sliced(c, cols, N)
        for x in range(N):
            qv = sum((((val[w] >> x) & 1) ^ ng) << i for i, (w, ng) in enumerate(ql))
            rv = sum((((val[w] >> x) & 1) ^ ng) << i for i, (w, ng) in enumerate(rl))
            assert (qv, rv) == divmod(x, D)
        total += _check_odc_domain(c, outs, cols, N, check_global=False)

    # 6. build_gated_onehot_gen_lit for m = 4, 5, 9, 17 and build_mux_tree_gen for b = 1, 3, 12
    for m_v in (4, 5, 9, 17):
        w_m = (m_v - 1).bit_length()
        c = Circuit(); en = c.input(); bw = [c.input() for _ in range(w_m)]
        res = build_gated_onehot_gen_lit(c, [(w, 0) for w in bw], (en, 0), m_v, allow_neg_out=False)
        outs = [w for w, _ in res if w >= 0]
        pairs = [(e, x) for e in (0, 1) for x in range(m_v)]
        cols = {w: 0 for w in [en] + bw}
        for idx_i, (ev, xv) in enumerate(pairs):
            if ev: cols[en] |= (1 << idx_i)
            for bi, w in enumerate(bw):
                if (xv >> bi) & 1: cols[w] |= (1 << idx_i)
        val = _eval_all_sliced(c, cols, len(pairs))
        for idx_i, (ev, xv) in enumerate(pairs):
            for j in range(m_v):
                assert ((val[res[j][0]] >> idx_i) & 1) == (1 if (ev and j == xv) else 0)
        total += _check_odc_domain(c, outs, cols, len(pairs), check_global=True)

    for b_v in (3, 12):
        w_b = (b_v - 1).bit_length()
        c = Circuit(); ww = [c.input() for _ in range(b_v)]; sw = [c.input() for _ in range(w_b)]
        out = build_mux_tree_gen(c, ww, sw)
        assert c.size([out]) == 3 * (b_v - 1) and c.count_nots() == 0
        # Exhaustive functional + ODC check on 256 structured (data, sel) inputs
        import random as _random
        rng = _random.Random(20261231 + b_v)
        N = 256
        cols = {w: rng.getrandbits(N) for w in ww}
        for w in sw: cols[w] = 0
        for idx_i in range(N):
            sv = idx_i % b_v
            for bi, w in enumerate(sw):
                if (sv >> bi) & 1: cols[w] |= (1 << idx_i)
        val = _eval_all_sliced(c, cols, N)
        for idx_i in range(N):
            sv = idx_i % b_v
            assert ((val[out] >> idx_i) & 1) == ((cols[ww[sv]] >> idx_i) & 1)
        total += _check_odc_domain(c, [out], cols, N, check_global=True)
    return total


def verify_cyclic_bijection_exhaustive():
    """Verify exact bijection onto all H_ne = C(B, 3) - 2c non-equilateral triples for k_exp = 3 (24,786) and 4 (171,666)."""
    total = 0
    for k_exp in (3, 4):
        cp = (1 << k_exp) + 1; B = 6 * cp; h = 3 * cp; qm1 = 2 * cp - 1
        seen = set()
        for y in range(qm1):
            for x in range(h):
                d1, d12 = ref_core_6c(x, y, cp)
                d2 = d12 - d1; d3 = B - d12
                assert d1 >= 1 and d2 >= 1 and d3 >= 1 and d1 < d3 and d2 <= d3
                assert not (d1 == 2 * cp and d2 == 2 * cp)
                for a in range(B):
                    u, v, w_v = a, (a + d1) % B, (a + d12) % B
                    tri = tuple(sorted((u, v, w_v)))
                    assert not (tri[1] - tri[0] == 2 * cp and tri[2] - tri[1] == 2 * cp)
                    seen.add(tri)
        assert len(seen) == H_ne_formula(k_exp) == comb(B, 3) - 2 * cp
        total += len(seen)
    return total


def verify_composite_query_and_e2e_pir():
    """Verify composite Query functional reference & zero-ODC, Preprocess exact gate count, descending-size layout,
    exact Answer gate count, and full end-to-end 2-server PIR correctness + Reconstruct ODCs."""
    import random as _random
    rng = _random.Random(20261231)
    total = 0

    # 1. Exact Preprocess_triple gate count + functional check on balanced (m=4, K=2) and unbalanced (m=5, K=2)
    for m_v, K_v in ((4, 2), (5, 2)):
        c = Circuit(); xw = [c.input() for _ in range(m_v ** 3)]
        T01, T02, T12 = build_preprocess_triple_flex(c, xw, m_v, K_v)
        outs = list(T01.values()) + list(T02.values()) + list(T12.values())
        Q_G = QG_formula(m_v, K_v)
        want_gp = 3 * m_v * (Q_G - K_v - m_v) * (Q_G - K_v)
        assert c.size(outs) == want_gp and c.count_nots() == 0
        # Functional check on 32 random cubes
        N = 32; cols = {w: rng.getrandbits(N) for w in xw}
        val = _eval_all_sliced(c, cols, N)
        widths = chunk_partition(m_v, K_v); starts = []; acc = 0
        for gw in widths: starts.append(acc); acc += gw
        for (ch0, mk0, ch1, mk1, i2), wire in T01.items():
            ref = 0
            for o0 in range(widths[ch0]):
                if (mk0 >> o0) & 1:
                    for o1 in range(widths[ch1]):
                        if (mk1 >> o1) & 1:
                            ref ^= cols[xw[((starts[ch0] + o0) * m_v + (starts[ch1] + o1)) * m_v + i2]]
            assert val[wire] == ref
        total += want_gp

    # 2. Descending-size sub-table layout alignment check on production (k_exp=4, m=17, K=2) and small (k_exp=3, m=5, K=2)
    for k_e, m_v, K_v in ((3, 5, 2), (4, 17, 2)):
        offs, tot_blks = subtable_layout_offsets(k_e, m_v, K_v)
        assert tot_blks == comb(6 * ((1 << k_e) + 1), 2) * (QG_formula(m_v, K_v) ** 2)
        total += len(offs)

    # 3. Exact gate-level Answer circuit check on k_exp=3 (B=54), m=1, b=1, K=1 (exact 74,304 XOR gates, 0 NOTs)
    B3 = 54; cp3 = 9; ca = Circuit()
    n_terms3 = (comb(B3 - 1, 2) - 1)
    fetched = {}
    for p in range(B3):
        fetched[(p, 0, 0)] = [ca.input() for _ in range(n_terms3)]
    d_out = build_answer_flex(ca, fetched, B3, 1, 1, 1)
    assert ca.size(d_out) == GA_formula(3, 1, 1, 1) == B3 * (n_terms3 - 1) and ca.count_nots() == 0
    total += ca.size(d_out)

    # 4. Composite Query functional reference check + zero-ODC check on BOTH small (3, 5, 3) and production (4, 17, 12)!
    #    Use deterministic structured witnesses hitting EVERY (blk, coord) pair across sel0/sel1/sel2 plus random samples
    #    so rare 1/(B*m) branches (e.g. coord == 16 in block blk) are deterministically witnessed.
    def _encode_idx(k_e, m_v, b_v, a_v, x_v, y_v, c0_v, c1_v, c2_v, cw_v):
        cp_ = (1 << k_e) + 1; s_b_, d_b_ = _factor_fermat(b_v); s_m_, d_m_ = _factor_fermat(m_v)
        b_lo_, b_hi_ = cw_v & ((1 << s_b_) - 1), cw_v >> s_b_
        a0_, a_hi_ = a_v & 1, a_v >> 1
        a_c_, a_r3_ = divmod(a_hi_, 3)
        x_c_, x_r3_ = divmod(x_v, 3)
        c0_lo_, c0_hi_ = c0_v & ((1 << s_m_) - 1), c0_v >> s_m_
        c1_lo_, c1_hi_ = c1_v & ((1 << s_m_) - 1), c1_v >> s_m_
        c2_lo_, c2_hi_ = c2_v & ((1 << s_m_) - 1), c2_v >> s_m_
        cur_ = y_v
        if d_b_ > 1: cur_ = cur_ * d_b_ + b_hi_
        cur_ = cur_ * 3 + x_r3_
        cur_ = cur_ * 3 + a_r3_
        cur_ = cur_ * cp_ + x_c_
        cur_ = cur_ * cp_ + a_c_
        if d_m_ > 1:
            cur_ = cur_ * d_m_ + c2_hi_
            cur_ = cur_ * d_m_ + c1_hi_
            cur_ = cur_ * d_m_ + c0_hi_
        cur_ = (cur_ << s_m_) | c2_lo_
        cur_ = (cur_ << s_m_) | c1_lo_
        cur_ = (cur_ << s_m_) | c0_lo_
        cur_ = (cur_ << 1) | a0_
        cur_ = (cur_ << s_b_) | b_lo_
        return cur_

    for k_e, m_v, b_v in ((3, 5, 3), (4, 17, 12)):
        cp = (1 << k_e) + 1; B = 6 * cp; h_ = 3 * cp; qm1_ = 2 * cp - 1
        H_ne = H_ne_formula(k_e); n0 = H_ne * (m_v ** 3) * b_v; bm = B * m_v
        cq, idx_w, u_w, oh_w, q2_w, cw_w = build_query_cyclic_tile(k_e, m_v, b_v)
        assert cq.count_nots() == 0 and cq.size(oh_w + q2_w + cw_w) == GQ_cyclic_tile(k_e, m_v, b_v)
        idxs = [0, 1, n0 - 1, n0 - 2]
        # Structured cover: for every block blk in [B] and every coord cv in [m_v], explicitly witness
        # sel0[blk]=1 (a=blk), sel1[blk]=1 (x=0,y=0 => d1=1, a=(blk-1)%B), sel2[blk]=1 (x=0,y=0 => d12=2, a=(blk-2)%B)
        # with contrasting (c0, c1, c2) so every bit of d01, d02, and GDec(m) is witnessed at every block!
        for blk in range(B):
            for cv in range(m_v):
                idx_xy = (blk * m_v + cv) % (h_ * qm1_)
                y_v, x_v = divmod(idx_xy, h_)
                idxs.append(_encode_idx(k_e, m_v, b_v, blk, x_v, y_v, cv, (cv + 1) % m_v, (cv + 2) % m_v, (blk + cv) % b_v))
            # Explicit sel1[blk]=1 and sel2[blk]=1 witnesses toggling MSB (m_v - 1) vs 0
            idxs.append(_encode_idx(k_e, m_v, b_v, (blk - 1) % B, 0, 0, 0, m_v - 1, 0, 0))
            idxs.append(_encode_idx(k_e, m_v, b_v, (blk - 1) % B, 0, 0, m_v - 1, 0, 0, 0))
            idxs.append(_encode_idx(k_e, m_v, b_v, (blk - 2) % B, 0, 0, 0, 0, m_v - 1, 0))
            idxs.append(_encode_idx(k_e, m_v, b_v, (blk - 2) % B, 0, 0, m_v - 1, 0, 0, 0))
        while len(idxs) < max(2048, B * (m_v + 4) + 3072):
            idxs.append(rng.randrange(n0))
        n_samp = len(idxs)
        cols = {w: 0 for w in idx_w + u_w}
        for s_i, iv in enumerate(idxs):
            for bi, w in enumerate(idx_w):
                if (iv >> bi) & 1: cols[w] |= (1 << s_i)
        for w in u_w: cols[w] = rng.getrandbits(n_samp)
        val = _eval_all_sliced(cq, cols, n_samp)
        for s_i, iv in enumerate(idxs):
            u, v, w_v, c0, c1, c2, cw_ref = ref_decode_index(iv, k_e, m_v, b_v)
            got_cw = sum(((val[w] >> s_i) & 1) << bi for bi, w in enumerate(cw_w))
            assert got_cw == cw_ref
            exp_pos = {u * m_v + c0, v * m_v + c1, w_v * m_v + c2}
            assert len(exp_pos) == 3
            for j in range(bm):
                oh_bit = (val[oh_w[j]] >> s_i) & 1
                assert oh_bit == (1 if j in exp_pos else 0)
                assert ((val[q2_w[j]] >> s_i) & 1) == (oh_bit ^ ((cols[u_w[j]] >> s_i) & 1))
        total += _check_odc_domain(cq, oh_w + q2_w + cw_w, cols, n_samp, check_global=False)

    # 5. Full end-to-end 2-server PIR test on (k_exp = 3 [B = 54], m = 5, b = 3, K = 2 [unbalanced widths 3, 2])
    #    using compiled Query circuit + exact 2D tiled server Answer evaluation + compiled Reconstruct circuit!
    k_e, m_v, b_v, K_v = 3, 5, 3, 2
    cp = 9; B = 54; H_ne = H_ne_formula(k_e); n0 = H_ne * (m_v ** 3) * b_v; bm = B * m_v
    cq, idx_w, u_w, oh_w, q2_w, cw_w = build_query_cyclic_tile(k_e, m_v, b_v)
    cr = Circuit()
    oh_r = [cr.input() for _ in range(bm)]
    a1_r = [cr.input() for _ in range(bm * b_v)]
    a2_r = [cr.input() for _ in range(bm * b_v)]
    cw_r = [cr.input() for _ in range((b_v - 1).bit_length())]
    out_r = build_reconstruct_flex(cr, oh_r, a1_r, a2_r, cw_r, b_v)
    assert cr.size([out_r]) == GR_formula(k_e, m_v, b_v) and cr.count_nots() == 0

    # Sparse non-trivial DB of 200 random 1-bits (including target indices) so we evaluate exact tiled servers in < 0.05s
    test_idxs = [0, 1, n0 - 1] + [rng.randrange(n0) for _ in range(13)]
    db_ones = {}
    for ti in test_idxs:
        db_ones[ti] = rng.randrange(2)
    for _ in range(200):
        db_ones[rng.randrange(n0)] = 1
    # Map active 1-bits to monomials (u, c0), (v, c1), (w_v, c2), cw
    active_mons = []
    for iv, bitv in db_ones.items():
        if bitv:
            u, v, w_v, c0, c1, c2, cw_v = ref_decode_index(iv, k_e, m_v, b_v)
            active_mons.append((u * m_v + c0, v * m_v + c1, w_v * m_v + c2, cw_v))

    for ti in test_idxs:
        u_vec = [rng.randrange(2) for _ in range(bm)]
        inp_q = [(ti >> bi) & 1 for bi in range(len(idx_w))] + u_vec
        res_q = cq.evaluate(inp_q, oh_w + q2_w + cw_w)
        oh_val = res_q[:bm]; q2_val = res_q[bm : 2 * bm]; cw_val = res_q[2 * bm:]
        a1 = [0] * (bm * b_v); a2 = [0] * (bm * b_v)
        for p0, p1, p2, cw_v in active_mons:
            for qv, ans in ((u_vec, a1), (q2_val, a2)):
                if qv[p1] and qv[p2]: ans[p0 * b_v + cw_v] ^= 1
                if qv[p0] and qv[p2]: ans[p1 * b_v + cw_v] ^= 1
                if qv[p0] and qv[p1]: ans[p2 * b_v + cw_v] ^= 1
        got_bit = cr.evaluate(oh_val + a1 + a2 + cw_val, [out_r])[0]
        assert got_bit == db_ones[ti]
        total += 1

    # Reconstruct ODC check on structured honest-execution witnesses covering every (q, cw) x 4 (a1, a2) pairs
    rec_samples = []
    for q in range(bm):
        b0, x0 = divmod(q, m_v)
        q1 = ((b0 + 1) % B) * m_v + x0
        q2 = ((b0 + 3) % B) * m_v + x0
        for cw_s in range(b_v):
            for pat in range(4):
                rec_samples.append(((q, q1, q2), cw_s, q, pat))
    N_rec = len(rec_samples)
    cols_r = {w: 0 for w in oh_r + a1_r + a2_r + cw_r}
    for w in a1_r + a2_r:
        cols_r[w] = rng.getrandbits(N_rec)
    for s_i, (qpos, cw_s, q_foc, pat) in enumerate(rec_samples):
        bit = 1 << s_i
        for qp in qpos: cols_r[oh_r[qp]] |= bit
        for bi, w in enumerate(cw_r):
            if (cw_s >> bi) & 1: cols_r[w] |= bit
        # Explicitly set (a1, a2) at (q_foc, cw_s) to pat in {0,1,2,3}
        w1 = a1_r[q_foc * b_v + cw_s]; w2 = a2_r[q_foc * b_v + cw_s]
        if pat & 1: cols_r[w1] |= bit
        else: cols_r[w1] &= ~bit
        if (pat >> 1) & 1: cols_r[w2] |= bit
        else: cols_r[w2] &= ~bit
    total += _check_odc_domain(cr, [out_r], cols_r, N_rec, check_global=False)
    return total


def _rep_bits(val, width, times):
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1: res = (res << cur_w) | cur
        n >>= 1
        if n: cur = (cur << cur_w) | cur; cur_w <<= 1
    return res


def verify_unrank_exhaustive_small():
    """EXHAUSTIVE all-valid-input verification (§8.5) of the procedure-defined index-only circuit
    build_unrank_cyclic_tile(k_exp, m, b) (inputs strictly i in [0, n_0), ZERO coin inputs) on EVERY SINGLE
    valid input i in {0, ..., n_0 - 1} for three small parameter sets covering 100% of PARAMS branches:
      - build_unrank_cyclic_tile(3, 4, 1): ALL 1,586,304 valid inputs (tests s_m=2, d_m=1, gdec_pow2)
      - build_unrank_cyclic_tile(3, 5, 1): ALL 3,098,250 valid inputs (tests s_m=0, d_m=5, gdec_split)
      - build_unrank_cyclic_tile(3, 5, 3): ALL 9,294,750 valid inputs (tests d_m=5, d_b=3, cw_w output)
    Total: 13,979,304 exhaustive all-valid-input evaluations (100% of every input domain, zero sampling)."""
    exh_bc = {}
    total_verified = 0
    cp = 9; B = 54; H_ne = 24786
    outer_tri = [None] * (H_ne // 2)
    for outer in range(H_ne // 2):
        cur = outer
        cur, a_c = divmod(cur, 9); cur, x_c = divmod(cur, 9)
        cur, a_r3 = divmod(cur, 3); y, x_r3 = divmod(cur, 3)
        a_hi = 3 * a_c + a_r3; x_v = 3 * x_c + x_r3
        u0, v0, w0 = ref_cyclic_triple_6c(a_hi << 1, x_v, y, 9)
        u1, v1, w1 = ref_cyclic_triple_6c((a_hi << 1) | 1, x_v, y, 9)
        outer_tri[outer] = (u0, v0, w0, u1, v1, w1)

    for m_v, b_v in ((4, 1), (5, 1), (5, 3)):
        n0 = H_ne * (m_v ** 3) * b_v; bm = B * m_v
        cu, idx_w, oh_w, cw_w = build_unrank_cyclic_tile(3, m_v, b_v, _branch_counts=exh_bc)
        assert cu.count_nots() == 0 and cu.size(oh_w + cw_w) == GQ_unrank_cyclic_tile(3, m_v, b_v)
        # Also verify exact additive decomposition GQ(3, m_v, b_v) = GQ_unrank(3, m_v, b_v) + B * m_v
        cq_chk, _, _, oh_c, q2_c, cw_c = build_query_cyclic_tile(3, m_v, b_v)
        assert cq_chk.size(oh_c + q2_c + cw_c) == GQ_unrank_cyclic_tile(3, m_v, b_v) + bm == GQ_cyclic_tile(3, m_v, b_v)
        s_m, d_m = _factor_fermat(m_v); s_b, d_b = _factor_fermat(b_v)
        assert s_b == 0
        stride = 2 * (m_v ** 3)
        m_c0 = [0] * m_v; m_c1 = [0] * m_v; m_c2 = [0] * m_v
        for c0 in range(m_v):
            for c1 in range(m_v):
                for c2 in range(m_v):
                    if d_m == 1:
                        off = (((c2 << s_m) | c1) << s_m | c0) << 1
                    else:
                        off = 2 * (c0 + d_m * (c1 + d_m * c2))
                    bit = 1 << off
                    m_c0[c0] |= bit; m_c1[c1] |= bit; m_c2[c2] |= bit
        n_outer = (H_ne // 2) * d_b
        assert n_outer * stride == n0
        b_outer = max(1, 65536 // stride)
        for start_o in range(0, n_outer, b_outer):
            end_o = min(n_outer, start_o + b_outer)
            n_vec = (end_o - start_o) * stride
            start_i = start_o * stride
            mk = (1 << n_vec) - 1
            cols = {}
            for bi, w in enumerate(idx_w):
                half = 1 << bi; step = half << 1
                if step <= n_vec:
                    blk = ((1 << half) - 1) << half
                    full = _rep_bits(blk, step, (n_vec + step) // step + 1)
                    cols[w] = (full >> (start_i & (step - 1))) & mk
                else:
                    col = 0; pos = 0
                    while pos < n_vec:
                        iv = start_i + pos
                        run_len = min(n_vec - pos, half - (iv & (half - 1)))
                        if (iv >> bi) & 1: col |= ((1 << run_len) - 1) << pos
                        pos += run_len
                    cols[w] = col
            val = _eval_all_sliced(cu, cols, n_vec)
            want = [0] * bm
            want_cw = [0] * len(cw_w)
            blk_ones = (1 << stride) - 1
            for loc_o, o_idx in enumerate(range(start_o, end_o)):
                sh = loc_o * stride
                if d_b == 1:
                    u0, v0, w0, u1, v1, w1 = outer_tri[o_idx]
                else:
                    t_hi, rem_low = divmod(o_idx, 9 * 9 * 3 * 3)
                    y_v, b_hi = divmod(t_hi, d_b)
                    u0, v0, w0, u1, v1, w1 = outer_tri[rem_low + (9 * 9 * 3 * 3) * y_v]
                    for bi_c in range(len(cw_w)):
                        if (b_hi >> bi_c) & 1:
                            want_cw[bi_c] |= blk_ones << sh
                for c_i in range(m_v):
                    want[u0 * m_v + c_i] |= m_c0[c_i] << sh
                    want[v0 * m_v + c_i] |= m_c1[c_i] << sh
                    want[w0 * m_v + c_i] |= m_c2[c_i] << sh
                    want[u1 * m_v + c_i] |= m_c0[c_i] << (sh + 1)
                    want[v1 * m_v + c_i] |= m_c1[c_i] << (sh + 1)
                    want[w1 * m_v + c_i] |= m_c2[c_i] << (sh + 1)
            for j in range(bm):
                assert val[oh_w[j]] == want[j]
            for bi_c, w_c in enumerate(cw_w):
                assert val[w_c] == want_cw[bi_c]
            total_verified += n_vec
    return total_verified, exh_bc


def branch_coverage_report(exh_bc):
    """Verify every branch fired in build_unrank_cyclic_tile for production PARAMS = [(4, 17, 12, 2)] is also
    fired inside the EXHAUSTIVELY all-valid-input verified small Unrank circuits {(3, 4, 1), (3, 5, 1), (3, 5, 3)}."""
    par_bc = {}
    for k_e, m_v, b_v, _ in PARAMS:
        build_unrank_cyclic_tile(k_e, m_v, b_v, _branch_counts=par_bc)
    missing = sorted(set(par_bc) - set(exh_bc))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    return [
        {"branch": nm, "exhaustive_small_firings": exh_bc.get(nm, 0), "params_firings": par_bc.get(nm, 0)}
        for nm in sorted(set(exh_bc) | set(par_bc))
    ]


# ----------------------------------------------------------------------------- Exact cost points & §9 native_points() interface
def point(k_exp, m, b, K):
    """Exact native-point record in rules.md §9 representation."""
    cp = (1 << k_exp) + 1; B = 6 * cp; H_ne = H_ne_formula(k_exp); P_pairs = comb(B, 2)
    eb_eq = (B - 3) * m * b; eb_full = (B - 2) * m * b
    assert W // 2 < eb_eq < eb_full <= W, f"single-block constraint failed: eb_eq={eb_eq}, eb_full={eb_full}"
    Q_G = QG_formula(m, K)
    n0 = H_ne * (m ** 3) * b
    S = (P_pairs * Q_G * Q_G - 1) * W + eb_eq
    R = P_pairs * K * K
    U = 3 * H_ne * m * b * K * K
    GA = GA_formula(k_exp, m, b, K)
    GP = GP_formula(k_exp, m, b, K)
    Cq = B * m
    Ca = B * m * b
    assert GA == U - Ca
    GQ_u = GQ_unrank_cyclic_tile(k_exp, m, b)
    GQ = GQ_u + Cq
    GR = GR_formula(k_exp, m, b)
    srv = {"S": S, "R": R, "B": R, "U": U, "GA": GA, "GP": GP, "Cq": Cq, "Ca": Ca}
    return {
        "id": f"c{cp}_m{m}_b{b}_K{K}",
        "family": "woodruff-yekhanin-cyclic-tile",
        "variant": "wy-kb3-tile-cyclic",
        "params": {"k_exp": k_exp, "c": cp, "B": B, "m": m, "b": b, "K": K, "w": W},
        "n0": n0,
        "servers": [dict(srv), dict(srv)],
        "GQ": GQ,
        "GR": GR,
        "kc": "perfect",
        "kp": "perfect",
    }


def native_points(grid_sizes=None, cap=None, w=W):
    """Required rules.md §9 native_points() export."""
    assert w == W
    return [point(k_e, m, b, K) for k_e, m, b, K in PARAMS]


def nominations():
    return [{"kind": "pad", "n": str(10 ** 10), "x": "c17_m17_b12_K2"}]


def small_case_test():
    """Required rules.md §8.5/§9 small_case_test() export."""
    n_sub = verify_submodules_exhaustive_global_odc()
    n_bij = verify_cyclic_bijection_exhaustive()
    n_exh_u, exh_bc = verify_unrank_exhaustive_small()
    n_e2e = verify_composite_query_and_e2e_pir()
    bc = branch_coverage_report(exh_bc)
    return {
        "mode": "small_case_test",
        "passed": True,
        "scheme": "wy-kb3-tile-cyclic",
        "branches_covered": True,
        "branch_count": len(bc),
        "exhaustive_unrank_all_valid_inputs": n_exh_u,
        "submodule_global_odc_gates": n_sub,
        "cyclic_bijection_triples": n_bij,
        "composite_and_e2e_checks": n_e2e,
        "headline_gq_unrank": GQ_unrank_cyclic_tile(4, 17, 12),
        "headline_gq": GQ_cyclic_tile(4, 17, 12),
        "headline_gr": GR_formula(4, 17, 12),
    }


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
        raise ValueError(f"Unknown mode: {mode}")


if __name__ == "__main__":
    main()
