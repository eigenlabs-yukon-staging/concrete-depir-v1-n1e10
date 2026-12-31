"""Cost script: Cyclic-orbit complete K_B^(3) Woodruff-Yekhanin 2-server PIR (wy-kb3-cyclic, rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates the exact cost theorem of proof.md (§0, §5)
for every odd integer p >= 5 and integer t >= 1 (putting B = 2^p, L_blk = 2^t, H = C(B, 3) = B*(B-1)*(B-2)/6,
m = B * L_blk, n_0 = H * L_blk^3, block width w = 32,768):
  - Because gcd(2^p, 3) = 1, the cyclic translation group Z_B acts freely on all C(B, 3) 3-subsets of Z_B,
    decomposing them into M(B) = (B - 1)*(B - 2) / 6 orbits, each with a unique canonical gap triple
    (d_1, d_2, d_3 = B - d_1 - d_2) satisfying 1 <= d_1 < d_3 and 1 <= d_2 <= d_3.
  - Putting h = B/2, q = (B - 2)/3 (exact even integer for all odd p >= 5), K_max = q/2 = (h - 1)/3,
    we have M(B) = h*q - K_max identically. The closed-form arithmetic circuit build_cyclic_unrank3(p) maps
    s = a + B*(x + h*y) in [0, C(B, 3)) (with a in [B], x in [h], y in [q], zero division!) bijectively to
    the three pairwise distinct block indicators (sel0, sel1, sel2) in U_cyclic(p) gates with 0 standalone NOTs
    (U_cyclic(5) = 253 gates with 0 global ODCs across all 4,960 triples; U_cyclic(7) = 673 gates).

Parameters: odd integer p >= 5 (B = 2^p), integer t >= 1 (L_blk = 2^t, m = B * L_blk, n_0 = C(B, 3) * L_blk^3).
    per server (both identical):
      S = n_0,  R = B_blk = ceil(n_0 / 32768),  U = n_0,
      GA = 4 * n_0 + 4 * C(B - 1, 2) * L_blk^2 - m,
      GP = 0,  Cq = m,  Ca = m
    client:
      GQ = U_cyclic(p) + 2*B + (4*B + 2)*t + B*GDec(t) + m,
      GR = 3*m - 1
    errors: perfect correctness (kc = p), perfect one-server privacy (kp = p).

Headline point at n = 10^10 bits: p5_t7 (p = 5 [B = 32], t = 7 [L_blk = 128], m = 4,096, n_0 = 10,401,873,920, pad):
  W = 52,039,839,744, S = P = 10,401,873,920, C = 8,192, L = 22,922 (GQ = 10,635, GR = 12,287), C*L = 187,777,024.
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


def Dec_pow2(k):
    if k == 1: return 0
    kL = k // 2
    return Dec_pow2(kL) + Dec_pow2(k - kL) + (1 << k)


def GDec(k):
    if k == 1: return 2
    kL = k // 2
    return GDec(kL) + Dec_pow2(k - kL) + (1 << k)


def _ldec_pow2(c, bits, allow_neg_out=False):
    k = len(bits)
    if k == 1:
        b0 = bits[0]
        return [_lNOT(b0), b0]
    if k == 2:
        x0, x1 = bits[0], bits[1]
        return [
            _lAND(c, _lNOT(x0), _lNOT(x1), allow_neg_out=allow_neg_out),
            _lAND(c, x0, _lNOT(x1), allow_neg_out=allow_neg_out),
            _lAND(c, _lNOT(x0), x1, allow_neg_out=allow_neg_out),
            _lAND(c, x0, x1, allow_neg_out=allow_neg_out),
        ]
    kL = k // 2
    L = _ldec_pow2(c, bits[:kL], allow_neg_out=True)
    R = _ldec_pow2(c, bits[kL:], allow_neg_out=True)
    return [_lAND(c, lv, rv, allow_neg_out=allow_neg_out) for rv in R for lv in L]


def _lgdec_pow2(c, en, bits, allow_neg_out=False):
    k = len(bits)
    if k == 1:
        b0 = bits[0]
        return [
            _lAND(c, en, _lNOT(b0), allow_neg_out=allow_neg_out),
            _lAND(c, en, b0, allow_neg_out=allow_neg_out),
        ]
    kL = k // 2
    L = _lgdec_pow2(c, en, bits[:kL], allow_neg_out=True)
    R = _ldec_pow2(c, bits[kL:], allow_neg_out=True)
    return [_lAND(c, lv, rv, allow_neg_out=allow_neg_out) for rv in R for lv in L]


# ----------------------------------------------------------------------------- Cyclic 3-subset unranking (§4.2)
def ref_cyclic_triple(s, p):
    """Reference cyclic bijection s in [0, C(2^p, 3)) -> ordered pairwise distinct triple (u, v, w) in Z_{2^p}^3."""
    B = 1 << p; h = B >> 1; q = (B - 2) // 3; K_max = q // 2
    a = s & (B - 1)
    t_v = s >> p
    y = t_v >> (p - 1)
    x = t_v & (h - 1)
    k = (y >> 1) + 1
    par = y & 1
    if x < h - k:
        d1, d2 = y + 1, x + 1
    elif par == 0:
        d1, d2 = h - k, h - x
    elif x > h - k:
        d1, d2 = h - k, k + h - x
    else:
        d1, d2 = h - K_max, K_max + k
    return a, (a + d1) & (B - 1), (a + d1 + d2) & (B - 1)


def build_cyclic_unrank3_into(c, s_l, p, _branch_counts=None):
    """Zero-NOT, zero-ODC uniform cyclic 3-subset unranker for B = 2^p (odd p >= 5, proof.md §4.2)."""
    assert p >= 5 and p % 2 == 1
    B = 1 << p; h = B >> 1; q = (B - 2) // 3; K_max = q // 2

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    a = s_l[:p]
    x = s_l[p : 2 * p - 1]
    par = s_l[2 * p - 1]
    y_hi = s_l[2 * p :]
    y = [par] + y_hi

    # 1. Low p-2 bits of x + y_hi + 1 and ge_h = [x + k >= h]
    xpk_lo, c_top = _ladd(c, x[:p - 2], y_hi, p - 2, cin=ONE_L, need_cout=True, _hit=_hit)
    ge_h = _lAND(c, x[p - 2], c_top)

    # 2. eq_h_ge = AND_{i=0..p-3} ~xpk_lo[i] (equals [x + k == h] whenever ge_h == 1)
    eq_h_ge = ONE_L
    for bit in xpk_lo:
        eq_h_ge = _lAND(c, eq_h_ge, _lNOT(bit))
    is_hole_ge = _lAND(c, par, eq_h_ge)

    # 3. y_p1 = y + 1 (exact width q.bit_length() == p - 1 for all odd p >= 5)
    y_p1, _ = _ladd(c, y, [], q.bit_length(), cin=ONE_L, _hit=_hit)
    y_p1 = y_p1 + [ZERO_L] * ((p - 1) - len(y_p1))

    # 4. d1 (p - 1 bits)
    c4_d1 = h - K_max
    d1 = []
    for i in range(p - 1):
        hk_i = _lNOT(y_hi[i]) if i < len(y_hi) else ONE_L
        c4_i = ONE_L if ((c4_d1 >> i) & 1) else ZERO_L
        d1_r = _lMUX(c, is_hole_ge, hk_i, c4_i, _hit=_hit)
        d1.append(_lMUX(c, ge_h, y_p1[i], d1_r, _hit=_hit))

    # 5. d12 = d1 + d2 (p bits, proof.md §4.2 exact reductions)
    d12_c1_lo, c_d12 = _ladd(c, y_p1[:p - 2], x[:p - 2], p - 2, cin=ONE_L, need_cout=True, _hit=_hit)
    d12_c1_pm2 = _lXOR(c, _lXOR(c, y_p1[p - 2], x[p - 2]), c_d12)
    d12_c1_msb_eff = _lOR(c, x[p - 2], c_d12)

    pre_inc = [_lXOR(c, _lNOT(xpk_lo[0]), _lAND(c, par, _lNOT(y_hi[0])))]
    for i in range(1, p - 2):
        if i == p - 3 and (K_max - 1) <= (h >> 2):
            _hit("pre_inc_narrow_p5")
            pre_inc.append(_lAND(c, _lNOT(par), _lNOT(xpk_lo[i])))
        else:
            _hit("pre_inc_general")
            pre_inc.append(_lMUX(c, par, _lNOT(xpk_lo[i]), _lNOT(x[i]), _hit=_hit))
    d12_r_lo, _ = _ladd(c, pre_inc, [], p - 2, cin=ONE_L, need_cout=False, _hit=_hit)
    d12_r_msb = _lOR(c, par, eq_h_ge)
    d12_lo = [_lMUX(c, ge_h, d12_c1_lo[i], d12_r_lo[i], _hit=_hit) for i in range(p - 2)]
    d12_pm2 = _lMUX(c, ge_h, d12_c1_pm2, _lNOT(d12_r_msb), _hit=_hit)
    d12_pm1 = _lAND(c, d12_c1_msb_eff, _lNOT(d12_pm2))
    d12 = d12_lo + [d12_pm2, d12_pm1]

    # 6. u = a, v = (a + d1) mod B, w = (a + d12) mod B
    v_bits, _ = _ladd(c, a, d1, p, cin=ZERO_L, _hit=_hit)
    w_bits, _ = _ladd(c, a, d12, p, cin=ZERO_L, _hit=_hit)
    sel0 = _ldec_pow2(c, a, allow_neg_out=False)
    sel1 = _ldec_pow2(c, v_bits, allow_neg_out=False)
    sel2 = _ldec_pow2(c, w_bits, allow_neg_out=False)
    return a, v_bits, w_bits, sel0, sel1, sel2


_U_CACHE = {}


def U_cyclic(p):
    """Exact procedure-defined gate count of build_cyclic_unrank3_into(p) for odd p >= 5."""
    if p not in _U_CACHE:
        B = 1 << p; N = comb(B, 3); w_s = (N - 1).bit_length()
        c = Circuit()
        s_l = [(c.input(), 0) for _ in range(w_s)]
        _, _, _, s0, s1, s2 = build_cyclic_unrank3_into(c, s_l, p)
        outs = [lit[0] for lit in (s0 + s1 + s2)]
        assert c.count_nots() == 0
        _U_CACHE[p] = c.size(outs)
    return _U_CACHE[p]


# ----------------------------------------------------------------------------- Query, Answer, Reconstruct (§4.2-4.4)
def build_query_cyclic(p, t, _branch_counts=None):
    """Complete zero-NOT Query circuit for wy-kb3-cyclic (odd p >= 5, t >= 1)."""
    assert p >= 5 and p % 2 == 1 and t >= 1
    B = 1 << p; L_blk = 1 << t; m_tot = B * L_blk
    H = comb(B, 3); w_s = (H - 1).bit_length()
    c = Circuit()
    # Index layout: i = a0 + L_blk * (a1 + L_blk * (a2 + L_blk * s))
    a0 = [(c.input(), 0) for _ in range(t)]
    a1 = [(c.input(), 0) for _ in range(t)]
    a2 = [(c.input(), 0) for _ in range(t)]
    s_l = [(c.input(), 0) for _ in range(w_s)]
    idx_w = [w for w, _ in (a0 + a1 + a2 + s_l)]
    u_w = [c.input() for _ in range(m_tot)]

    _, _, _, sel0, sel1, sel2 = build_cyclic_unrank3_into(c, s_l, p, _branch_counts=_branch_counts)
    d01 = [_lXOR(c, a0[j], a1[j]) for j in range(t)]
    d02 = [_lXOR(c, a0[j], a2[j]) for j in range(t)]

    oh = []
    for blk in range(B):
        en = _lOR(c, _lOR(c, sel0[blk], sel1[blk]), sel2[blk])
        idx_u = [
            _lXOR(c, _lXOR(c, a0[j], _lAND(c, sel1[blk], d01[j])), _lAND(c, sel2[blk], d02[j]))
            for j in range(t)
        ]
        oh.extend([lit[0] for lit in _lgdec_pow2(c, en, idx_u, allow_neg_out=False)])
    q2 = [c.XOR(u_w[j], oh[j]) for j in range(m_tot)]
    assert c.count_nots() == 0
    return c, idx_w, u_w, oh, q2


def GQ_formula(p, t):
    B = 1 << p; L_blk = 1 << t
    return U_cyclic(p) + 2 * B + (4 * B + 2) * t + B * GDec(t) + B * L_blk


def GA_formula(p, t):
    B = 1 << p; L_blk = 1 << t; m_tot = B * L_blk
    n0 = comb(B, 3) * (L_blk ** 3)
    return 4 * n0 + 4 * comb(B - 1, 2) * (L_blk ** 2) - m_tot


def GR_formula(p, t):
    B = 1 << p; L_blk = 1 << t
    return 3 * B * L_blk - 1


def build_answer(p, t):
    """Exact 3-stage factored gradient Answer_j circuit for wy-kb3-cyclic (0 NOTs, proof.md §4.3)."""
    B = 1 << p; L_blk = 1 << t; H = comb(B, 3); m_tot = B * L_blk
    n0 = H * (L_blk ** 3)
    c = Circuit()
    x_w = [c.input() for _ in range(n0)]
    q_w = [c.input() for _ in range(m_tot)]

    # Map sorted triple (b1 < b2 < b3) -> (s, perm) where perm maps axis of (b1,b2,b3) to cyclic (u,v,w) axis
    triple_src = {}
    for s in range(H):
        u, v, w = ref_cyclic_triple(s, p)
        ordered = sorted([(u, 0), (v, 1), (w, 2)])
        b1, b2, b3 = ordered[0][0], ordered[1][0], ordered[2][0]
        ax_map = (ordered[0][1], ordered[1][1], ordered[2][1])
        triple_src[(b1, b2, b3)] = (s, ax_map)
    assert len(triple_src) == H

    def x_wire(b1, b2, b3, x1, x2, x3):
        s, (p0, p1, p2) = triple_src[(b1, b2, b3)]
        coords = [0, 0, 0]
        coords[p0] = x1; coords[p1] = x2; coords[p2] = x3
        idx = ((s * L_blk + coords[2]) * L_blk + coords[1]) * L_blk + coords[0]
        return x_w[idx]

    # Stage 1: U[b1, b2, x1, x2] for 0 <= b1 < b2 <= B - 2
    U = {}
    for b1 in range(B - 2):
        for b2 in range(b1 + 1, B - 1):
            for x1 in range(L_blk):
                for x2 in range(L_blk):
                    acc = None
                    for b3 in range(b2 + 1, B):
                        for x3 in range(L_blk):
                            prod = c.AND(x_wire(b1, b2, b3, x1, x2, x3), q_w[b3 * L_blk + x3])
                            acc = prod if acc is None else c.XOR(acc, prod)
                    U[(b1, b2, x1, x2)] = acc

    # Stage 2: V[b2, b3, x2, x3] for 1 <= b2 < b3 <= B - 1
    V = {}
    for b2 in range(1, B - 1):
        for b3 in range(b2 + 1, B):
            for x2 in range(L_blk):
                for x3 in range(L_blk):
                    acc = None
                    for b1 in range(b2):
                        for x1 in range(L_blk):
                            prod = c.AND(x_wire(b1, b2, b3, x1, x2, x3), q_w[b1 * L_blk + x1])
                            acc = prod if acc is None else c.XOR(acc, prod)
                    V[(b2, b3, x2, x3)] = acc

    # Stage 3: D[blk, xp]
    outs = []
    for blk in range(B):
        for xp in range(L_blk):
            acc = None
            for b2 in range(blk + 1, B - 1):
                for x2 in range(L_blk):
                    prod = c.AND(U[(blk, b2, xp, x2)], q_w[b2 * L_blk + x2])
                    acc = prod if acc is None else c.XOR(acc, prod)
            if blk <= B - 2:
                for b1 in range(blk):
                    for x1 in range(L_blk):
                        prod = c.AND(U[(b1, blk, x1, xp)], q_w[b1 * L_blk + x1])
                        acc = prod if acc is None else c.XOR(acc, prod)
            for b2 in range(1, blk):
                for x2 in range(L_blk):
                    prod = c.AND(V[(b2, blk, x2, xp)], q_w[b2 * L_blk + x2])
                    acc = prod if acc is None else c.XOR(acc, prod)
            outs.append(acc)
    assert c.count_nots() == 0
    return c, x_w, q_w, outs


def build_reconstruct(m_tot):
    """Exact (3*m_tot - 1)-gate Reconstruct circuit (0 NOTs, proof.md §4.4)."""
    c = Circuit()
    oh = [c.input() for _ in range(m_tot)]
    a1 = [c.input() for _ in range(m_tot)]
    a2 = [c.input() for _ in range(m_tot)]
    acc = None
    for q in range(m_tot):
        d = c.XOR(a1[q], a2[q])
        p = c.AND(oh[q], d)
        acc = p if acc is None else c.XOR(acc, p)
    assert c.count_nots() == 0
    return c, oh, a1, a2, acc


# ----------------------------------------------------------------------------- bit-sliced helpers & §8.5 tests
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


def _rep_bits(val, width, times):
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1: res = (res << cur_w) | cur
        n >>= 1
        if n: cur = (cur << cur_w) | cur; cur_w <<= 1
    return res


def _check_odc_sliced(c, outputs, idx_wires, n_vecs, coin_wires=(), check_global=False):
    """Exact bit-sliced ODC check over all n_vecs inputs (plus fixed/varied coin patterns)."""
    import random as _random
    mask = (1 << n_vecs) - 1
    cols = {}
    for bi, w in enumerate(idx_wires):
        half = 1 << bi; blk = ((1 << half) - 1) << half; step = half << 1
        cols[w] = _rep_bits(blk, step, (n_vecs + step - 1) // step) & mask
    if coin_wires:
        rng = _random.Random(20261231)
        for w in coin_wires:
            cols[w] = rng.getrandbits(n_vecs) & mask
    base = _eval_all_sliced(c, cols, n_vecs)
    op, a0, a1 = c.op, c.arg0, c.arg1
    n_nodes = len(op)
    fanout = [[] for _ in range(n_nodes)]
    for i in range(n_nodes):
        if 1 <= op[i] <= 15:
            fanout[a0[i]].append(i); fanout[a1[i]].append(i)
    out_set = set(outputs)
    gates = [i for i in range(n_nodes) if 1 <= op[i] <= 15]
    assert c.count_nots() == 0
    for g_id in gates:
        cone_set = set(); st = list(fanout[g_id])
        while st:
            u = st.pop()
            if u not in cone_set:
                cone_set.add(u); st.extend(fanout[u])
        cone = sorted(cone_set)
        v2 = {g_id: (~base[g_id]) & mask}
        for j in cone:
            v2[j] = _slice(op[j], v2.get(a0[j], base[a0[j]]), v2.get(a1[j], base[a1[j]]), mask)
        obs = 0
        for o in cone:
            if o in out_set: obs |= base[o] ^ v2[o]
        if g_id in out_set: obs |= mask
        assert obs != 0, f"dead gate {g_id}"
        gv = base[g_id] & obs
        assert gv != 0 and gv != obs, f"const-replaceable gate {g_id}"
        for cand in (a0[g_id], a1[g_id]):
            cv = base[cand] & obs
            assert cv != gv and ((~base[cand]) & obs) != gv, f"own-input-replaceable gate {g_id}"
        if check_global:
            for w in range(n_nodes):
                if w == g_id or w in cone_set: continue
                cv = base[w] & obs
                assert cv != gv and ((~base[w]) & obs) != gv, f"global-replaceable gate {g_id} by {w}"
    return len(gates)


PARAMS = [(5, 7)]  # Headline point: p5_t7 (B = 32, L_blk = 128, m = 4,096, C = 8,192, L = 22,922, C*L = 187,777,024)


def verify_cyclic_unrank_exhaustive_p5():
    """Exhaustive bijection + zero-NOT + FULL GLOBAL ODC check on build_cyclic_unrank3_into(p = 5) [ALL 4,960 triples]."""
    p = 5; B = 32; N = comb(B, 3); w_s = (N - 1).bit_length()
    c = Circuit(); s_w = [c.input() for _ in range(w_s)]; s_l = [(w, 0) for w in s_w]
    ub, vb, wb, s0, s1, s2 = build_cyclic_unrank3_into(c, s_l, p)
    outs = [lit[0] for lit in (s0 + s1 + s2)]
    assert c.count_nots() == 0 and c.size(outs) == U_cyclic(5) == 253
    cols = {w: sum((1 << rk) for rk in range(N) if (rk >> bi) & 1) for bi, w in enumerate(s_w)}
    val = _eval_all_sliced(c, cols, N)
    seen = set()
    for rk in range(N):
        u_ref, v_ref, w_ref = ref_cyclic_triple(rk, 5)
        u = sum((((val[w] >> rk) & 1) ^ ng) << i for i, (w, ng) in enumerate(ub))
        v = sum((((val[w] >> rk) & 1) ^ ng) << i for i, (w, ng) in enumerate(vb))
        w = sum((((val[w] >> rk) & 1) ^ ng) << i for i, (w, ng) in enumerate(wb))
        assert (u, v, w) == (u_ref, v_ref, w_ref)
        assert len({u, v, w}) == 3 and 0 <= u < B and 0 <= v < B and 0 <= w < B
        for blk in range(B):
            assert ((val[s0[blk][0]] >> rk) & 1) == (1 if blk == u else 0)
            assert ((val[s1[blk][0]] >> rk) & 1) == (1 if blk == v else 0)
            assert ((val[s2[blk][0]] >> rk) & 1) == (1 if blk == w else 0)
        seen.add(tuple(sorted((u, v, w))))
    assert len(seen) == N
    g_cnt = _check_odc_sliced(c, outs, s_w, N, check_global=True)
    return N + g_cnt


def verify_cyclic_orbits_p7():
    """Verify all M(128) = 2,667 canonical cyclic orbits and 0 NOTs for p = 7 (B = 128)."""
    p = 7; B = 128; M = (B - 1) * (B - 2) // 6; N = comb(B, 3); w_s = (N - 1).bit_length()
    c = Circuit(); s_w = [c.input() for _ in range(w_s)]; s_l = [(w, 0) for w in s_w]
    ub, vb, wb, s0, s1, s2 = build_cyclic_unrank3_into(c, s_l, p)
    outs = [lit[0] for lit in (s0 + s1 + s2)]
    assert c.count_nots() == 0 and c.size(outs) == U_cyclic(7) == 673
    seen = set()
    for t_v in range(M):
        rk = (t_v << 7) | ((t_v * 31) & 127)
        inp = [(rk >> i) & 1 for i in range(w_s)]
        res = c.evaluate(inp, [w for w, _ in (ub + vb + wb)])
        u = sum((res[i] ^ ub[i][1]) << i for i in range(7))
        v = sum((res[7 + i] ^ vb[i][1]) << i for i in range(7))
        w = sum((res[14 + i] ^ wb[i][1]) << i for i in range(7))
        assert (u, v, w) == ref_cyclic_triple(rk, 7)
        d1 = (v - u) & 127; d2 = (w - v) & 127; d3 = (u - w) & 127
        assert d1 >= 1 and d2 >= 1 and d3 >= 1 and d1 + d2 + d3 == 128 and d1 < d3 and d2 <= d3
        seen.add((d1, d2))
    assert len(seen) == M
    return M


def verify_query_exhaustive_p5_t1():
    """Exhaustive functional reference + zero-NOT + zero-ODC check on COMPLETE build_query_cyclic(5, 1) [ALL 39,680 indices]."""
    p, t = 5, 1; B = 32; H = comb(B, 3); N = H * 8; m_tot = 64
    c, idx_w, u_w, oh, q2 = build_query_cyclic(p, t)
    assert c.count_nots() == 0 and c.size(oh + q2) == GQ_formula(p, t) == 575
    mk = (1 << N) - 1
    cols = {}
    for bi, w in enumerate(idx_w):
        half = 1 << bi; blk = ((1 << half) - 1) << half; step = half << 1
        cols[w] = _rep_bits(blk, step, (N + step - 1) // step) & mk
    want_oh = [0] * m_tot
    for s in range(H):
        u, v, w = ref_cyclic_triple(s, 5)
        base_i = s << 3
        for a2 in (0, 1):
            for a1 in (0, 1):
                for a0 in (0, 1):
                    bit = 1 << (base_i | (a2 << 2) | (a1 << 1) | a0)
                    want_oh[2 * u + a0] |= bit
                    want_oh[2 * v + a1] |= bit
                    want_oh[2 * w + a2] |= bit
    for u_pat in (0, 0x5555555555555555):
        for j, w in enumerate(u_w):
            cols[w] = mk if ((u_pat >> j) & 1) else 0
        val = _eval_all_sliced(c, cols, N)
        for j in range(m_tot):
            assert val[oh[j]] == want_oh[j]
            assert val[q2[j]] == (want_oh[j] ^ cols[u_w[j]])
    g_cnt = _check_odc_sliced(c, oh + q2, idx_w, N, coin_wires=u_w, check_global=False)
    return 2 * N + g_cnt


def verify_gdec_global_odc():
    """Exhaustive global kind-3 ODC verification on _lgdec_pow2(t) for t = 1..7."""
    total = 0
    for t in range(1, 8):
        c = Circuit()
        en = (c.input(), 0)
        bits = [(c.input(), 0) for _ in range(t)]
        outs = [lit[0] for lit in _lgdec_pow2(c, en, bits, allow_neg_out=False)]
        assert c.count_nots() == 0 and c.size(outs) == GDec(t)
        total += _check_odc_sliced(c, outs, [en[0]] + [w for w, _ in bits], 1 << (t + 1), check_global=True)
    return total


def verify_e2e_and_reconstruct_p5_t1():
    """Verify exact Answer gate count, end-to-end 2-server PIR, and global Reconstruct kind-3 on (p = 5, t = 1)."""
    import random as _random
    p, t = 5, 1; B = 32; L_blk = 2; m_tot = 64; H = comb(B, 3); n0 = H * 8
    cq, idx_w, u_w, oh_q, q2_q = build_query_cyclic(p, t)
    ca, x_a, q_a, outs_a = build_answer(p, t)
    cr, oh_r, a1_r, a2_r, out_r = build_reconstruct(m_tot)
    assert ca.size(outs_a) == GA_formula(p, t)
    assert cr.size([out_r]) == GR_formula(p, t) == 191

    # End-to-end PIR test on deterministic DB across 32 diverse (index, coin) executions via bit-slicing!
    rng = _random.Random(20261231)
    db = [rng.randrange(2) for _ in range(n0)]
    n_test = 32
    test_idx = [0, 1, 7, 8, n0 - 1] + [rng.randrange(n0) for _ in range(n_test - 5)]
    test_u = [rng.getrandbits(m_tot) for _ in range(n_test)]
    mk = (1 << n_test) - 1
    cols_q = {w: sum((1 << k) for k in range(n_test) if (test_idx[k] >> bi) & 1) for bi, w in enumerate(idx_w)}
    for j, w in enumerate(u_w):
        cols_q[w] = sum((1 << k) for k in range(n_test) if (test_u[k] >> j) & 1)
    val_q = _eval_all_sliced(cq, cols_q, n_test)

    cols_a1 = {x_a[i]: (mk if db[i] else 0) for i in range(n0)}
    cols_a2 = dict(cols_a1)
    for j in range(m_tot):
        cols_a1[q_a[j]] = cols_q[u_w[j]]
        cols_a2[q_a[j]] = val_q[q2_q[j]]
    val_a1 = _eval_all_sliced(ca, cols_a1, n_test)
    val_a2 = _eval_all_sliced(ca, cols_a2, n_test)

    cols_r = {}
    for j in range(m_tot):
        cols_r[oh_r[j]] = val_q[oh_q[j]]
        cols_r[a1_r[j]] = val_a1[outs_a[j]]
        cols_r[a2_r[j]] = val_a2[outs_a[j]]
    val_r = _eval_all_sliced(cr, cols_r, n_test)
    want_out = sum((1 << k) for k in range(n_test) if db[test_idx[k]])
    assert val_r[out_r] == want_out

    # Global honest-execution non-descendant wire-replacement check on ALL 191 gates of Reconstruct(64)!
    # Generate honest (oh, a1, a2) tuples directly from degree-3 single-monomial DBs (proof.md §4.4)
    samples = []
    def add_honest(q_triple, u_mask, mon_triple):
        # mon_triple = None (x=0) or (e0, e1, e2)
        oh_v = 0
        for qpos in q_triple: oh_v |= (1 << qpos)
        q2_mask = u_mask ^ oh_v
        a1_v = 0; a2_v = 0
        if mon_triple is not None:
            e0, e1, e2 = mon_triple
            for qm, target in ((u_mask, 1), (q2_mask, 2)):
                v0 = (qm >> e0) & 1; v1 = (qm >> e1) & 1; v2 = (qm >> e2) & 1
                res_m = ((v1 & v2) << e0) | ((v0 & v2) << e1) | ((v0 & v1) << e2)
                if target == 1: a1_v = res_m
                else: a2_v = res_m
        samples.append((oh_v, a1_v, a2_v))

    # Structured witnesses covering every q in [64] (x=0, u=0, u=1_Q, shifted offset, 4th-block witness)
    for blk in range(B):
        for xp in range(L_blk):
            qpos = blk * L_blk + xp
            b2 = (blk + 1) % B; b3 = (blk + 2) % B; b4 = (blk + 3) % B
            Q = (qpos, b2 * L_blk, b3 * L_blk)
            oh_m = (1 << Q[0]) | (1 << Q[1]) | (1 << Q[2])
            add_honest(Q, 0, None)
            add_honest(Q, 0, Q)
            add_honest(Q, oh_m, Q)
            # Off-query offset for p[q] vs d[q]
            Q_off = (blk * L_blk + (xp ^ 1), b2 * L_blk, b3 * L_blk)
            oh_off = (1 << Q_off[0]) | (1 << Q_off[1]) | (1 << Q_off[2])
            add_honest(Q_off, 0, Q)
            add_honest(Q_off, oh_off, Q)
            # 4th-block witness
            add_honest(Q, 1 << (b4 * L_blk), (b2 * L_blk, b3 * L_blk, b4 * L_blk))
    for _ in range(1200):
        blks = rng.sample(range(B), 3)
        Q = tuple(b * L_blk + rng.randrange(L_blk) for b in blks)
        u_m = rng.getrandbits(m_tot) if rng.randrange(2) else 0
        if rng.randrange(3) == 0:
            add_honest(Q, u_m, Q)
        else:
            eb = rng.sample(range(B), 3)
            add_honest(Q, u_m, tuple(b * L_blk + rng.randrange(L_blk) for b in eb))

    ns = len(samples); mks = (1 << ns) - 1
    cols_h = {}
    for j in range(m_tot):
        cols_h[oh_r[j]] = sum((1 << k) for k, (ov, _, _) in enumerate(samples) if (ov >> j) & 1)
        cols_h[a1_r[j]] = sum((1 << k) for k, (_, a1v, _) in enumerate(samples) if (a1v >> j) & 1)
        cols_h[a2_r[j]] = sum((1 << k) for k, (_, _, a2v) in enumerate(samples) if (a2v >> j) & 1)
    base = _eval_all_sliced(cr, cols_h, ns)
    op_r, a0_r, a1_ra = cr.op, cr.arg0, cr.arg1
    n_nodes = len(op_r)
    fanout = [[] for _ in range(n_nodes)]
    for i in range(n_nodes):
        if 1 <= op_r[i] <= 15:
            fanout[a0_r[i]].append(i); fanout[a1_ra[i]].append(i)
    gates = [i for i in range(n_nodes) if 1 <= op_r[i] <= 15]
    for g_id in gates:
        cone_set = set(); st = list(fanout[g_id])
        while st:
            u = st.pop()
            if u not in cone_set: cone_set.add(u); st.extend(fanout[u])
        cone = sorted(cone_set)
        v2 = {g_id: (~base[g_id]) & mks}
        for j in cone:
            v2[j] = _slice(op_r[j], v2.get(a0_r[j], base[a0_r[j]]), v2.get(a1_ra[j], base[a1_ra[j]]), mks)
        obs = (base[out_r] ^ v2[out_r]) if g_id != out_r else mks
        assert obs != 0, ("RECON-DEAD", g_id)
        gv = base[g_id] & obs
        assert gv != 0 and gv != obs, ("RECON-CONST", g_id)
        for w in range(n_nodes):
            if w == g_id or w in cone_set: continue
            cv = base[w] & obs
            assert cv != gv and ((~base[w]) & obs) != gv, ("RECON-GLOB", g_id, w)
    return n_test + len(gates) * ns


def branch_coverage_report(per_par_precomputed=None):
    per_exh, per_cases = {}, {}
    # p = 5 is exhaustively verified on ALL 4,960 triples (and ALL 39,680 Query(5, 1) indices)!
    bc5 = {}
    build_query_cyclic(5, 1, _branch_counts=bc5)
    for name, cnt in bc5.items():
        per_exh[name] = per_exh.get(name, 0) + cnt
        per_cases.setdefault(name, []).append(((5, 1), cnt))
    if per_par_precomputed is not None:
        per_par = per_par_precomputed
    else:
        per_par = {}
        for p, t in PARAMS:
            bc = {}
            build_query_cyclic(p, t, _branch_counts=bc)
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
    import random as _random
    checked = 0
    # 1. Exhaustive bijection + zero-NOT + FULL GLOBAL ODC on build_cyclic_unrank3(5) [ALL 4,960 triples]
    checked += verify_cyclic_unrank_exhaustive_p5()
    # 2. Exhaustive 2,667 gap orbits + zero-NOT check on build_cyclic_unrank3(7) [B = 128]
    checked += verify_cyclic_orbits_p7()
    # 3. Exhaustive functional + zero-NOT + zero-ODC check on COMPLETE build_query_cyclic(5, 1) [ALL 39,680 indices]
    checked += verify_query_exhaustive_p5_t1()
    # 4. Exhaustive global kind-3 ODC check on GDec(t) for t = 1..7
    checked += verify_gdec_global_odc()
    # 5. Exact Answer gate count + E2E 2-server PIR + global Reconstruct kind-3 on (p = 5, t = 1)
    checked += verify_e2e_and_reconstruct_p5_t1()
    # 6. Production circuit build + exact GQ_formula + sampled functional reference check on PARAMS = [(5, 7)]
    per_par = {}
    rng = _random.Random(20261231)
    for p, t in PARAMS:
        bc = {}
        c, idx_w, u_w, oh, q2 = build_query_cyclic(p, t, _branch_counts=bc)
        B = 1 << p; L_blk = 1 << t; m_tot = B * L_blk; H = comb(B, 3); n0 = H * (L_blk ** 3)
        assert c.count_nots() == 0 and c.size(oh + q2) == GQ_formula(p, t)
        n_samp = 512
        s_idx = [0, 1, n0 - 1] + [rng.randrange(n0) for _ in range(n_samp - 3)]
        u_vals = [rng.getrandbits(m_tot) for _ in range(n_samp)]
        cols = {w: sum((1 << k) for k in range(n_samp) if (s_idx[k] >> bi) & 1) for bi, w in enumerate(idx_w)}
        for j, w in enumerate(u_w):
            cols[w] = sum((1 << k) for k in range(n_samp) if (u_vals[k] >> j) & 1)
        val = _eval_all_sliced(c, cols, n_samp)
        for k in range(n_samp):
            iv = s_idx[k]
            a0 = iv & (L_blk - 1); iv >>= t
            a1 = iv & (L_blk - 1); iv >>= t
            a2 = iv & (L_blk - 1); s = iv >> t
            u_b, v_b, w_b = ref_cyclic_triple(s, p)
            want_pos = {u_b * L_blk + a0, v_b * L_blk + a1, w_b * L_blk + a2}
            assert len(want_pos) == 3
            for j in want_pos:
                assert ((val[oh[j]] >> k) & 1) == 1
                assert ((val[q2[j]] >> k) & 1) == (((u_vals[k] >> j) & 1) ^ 1)
            # Check total Hamming weight of oh on sample k is exactly 3
            wt = sum(((val[oh[j]] >> k) & 1) for j in range(m_tot))
            assert wt == 3
        checked += n_samp
        for name, cnt in bc.items():
            per_par[name] = per_par.get(name, 0) + cnt
    return checked, per_par


# ----------------------------------------------------------------------------- cost theorem (§5)
def point(p, t, w=W):
    if p < 5 or p % 2 == 0 or t < 1:
        raise ValueError("needs odd integer p >= 5 and integer t >= 1")
    B = 1 << p; L_blk = 1 << t; m_tot = B * L_blk
    n0 = comb(B, 3) * (L_blk ** 3)
    r_blks = (n0 + w - 1) // w
    ga = GA_formula(p, t)
    server = dict(
        S=n0,
        R=r_blks,
        B=r_blks,
        U=n0,
        GA=ga,
        GP=0,
        Cq=m_tot,
        Ca=m_tot,
    )
    return dict(
        id=f"p{p}_t{t}",
        family="woodruff-yekhanin",
        variant="wy-kb3-cyclic",
        params=dict(p=p, B=B, t=t, L_blk=L_blk),
        source_stated=True,
        n0=n0,
        servers=[dict(server), dict(server)],
        GQ=GQ_formula(p, t),
        GR=GR_formula(p, t),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(p, t, w) for p, t in PARAMS]


def nominations():
    return []


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for pt in native_points():
            s = pt["servers"][0]
            Wv = W * s["R"] + s["GA"]
            C = s["Cq"] + s["Ca"]
            L = pt["GQ"] + pt["GR"]
            print(pt["id"], "n0=%d" % pt["n0"], "W=%d" % Wv, "S=%d" % s["S"],
                  "C=%d" % C, "L=%d" % L, "P=%d" % (s["S"] + s["GP"]), "C*L=%d" % (C * L))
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
        for pt in pts:
            s1, s2 = pt["servers"][0], pt["servers"][1]
            out.append({
                "id": pt["id"],
                "n0": str(pt["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(pt["GQ"]),
                "gr": str(pt["GR"]),
                "kc": "p",
                "kp": "p",
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": nominations()}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
