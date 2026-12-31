"""Cost script: 1D Four-Russians Block-Striped Tiled Cyclic K_{2^p}^{(3)} Woodruff-Yekhanin 2-server PIR
(wy-kb3-1d-tile, rules.md rev 6.4).

Standard library only, exact integers, deterministic.
For every odd integer p >= 5 (B = 2^p), integer t >= 2 (L_blk = 2^t, m = B * L_blk, H = C(B, 3),
n_0 = H * L_blk^3), and integer K with 1 <= K <= L_blk // 2 (g_lo = L_blk // K >= 2, r_hi = L_blk % K,
g_hi = g_lo + 1, Q_G = r_hi * 2^{g_hi} + (K - r_hi) * 2^{g_lo}), block width w = 32,768:
  - Client Query and Reconstruct use the free Z_{2^p} cyclic-orbit 3-subset unranking circuit
    build_cyclic_unrank3_into(p) (sole procedure-defined count U_cyclic(p), 0 NOTs, 0 global ODCs):
      G_Q = U_cyclic(p) + 2*B + (4*B + 2)*t + B*GDec(t) + m,    G_R = 3*m - 1.
  - Each server partitions every block b in [B]'s L_blk coordinates into K contiguous chunks of balanced
    widths g_0 >= ... >= g_{K-1} (g_hi or g_lo) and precomputes 1D Four-Russians linear tables T[b, ch]
    of 2^{g_{ch}} entries covering all E(b) = (C(b, 2) + C(B - 1 - b, 2)) * L_blk^2 Stage-1 (U) and
    Stage-2 (V) target bits sharing query chunk q_j[b, ch] in {0, 1}^{g_{ch}}.
  - Transposed descending-width power-of-two block striping splits each T[b, ch] into r(b) = ceil(E(b) / w)
    independent power-of-two sub-tables T[b, ch, s] of 2^{g_{ch}} blocks each, sorted by descending g_{ch}
    with a smallest-tail slice placed last: 0 addressing gates, M_1D = sum_b r(b),
    tail_bits = min_b (((E(b) - 1) mod w) + 1):
      S_j = (M_1D * Q_G - 1) * w + tail_bits,
      R_j = B_j = K * M_1D,
      U_j = 2 * K * H * L_blk^2,
      G_A,j = 2 * K * H * L_blk^2 + 4 * C(B - 1, 2) * L_blk^2 - m,
      G_P,j = 2 * H * L_blk^2 * (Q_G - K - L_blk),
      C_q,j = C_a,j = m.
    Errors: perfect correctness (kc = p), perfect one-server privacy (kp = p).

Headline point at n = 10^10 bits: p5_t7_K8 (p = 5 [B = 32], t = 7 [L_blk = 128], K = 8 [g = 16], pad):
  W = 2,635,132,928, S = 85,487,029,043,200, C = 8,192, L = 22,922, P = 170,677,076,213,760.
"""
from math import comb

W = 32768
ZERO, ONE = -1, -2
ZERO_L, ONE_L = (ZERO, 0), (ONE, 0)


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
        if a in consts and b in consts: return ONE if f(consts[a], consts[b]) else ZERO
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
        for idx, v in zip(self.inputs, values): val[idx] = v
        for i in range(len(op)):
            k = op[i]
            if k == 0: continue
            elif k == 16: val[i] = 1 - val[a0[i]]
            else: val[i] = (k >> (2 * val[a0[i]] + val[a1[i]])) & 1
        return [(0 if o == ZERO else (1 if o == ONE else val[o])) for o in outputs]


# ----------------------------------------------------------------------------- Signed-literal primitives (0 NOTs)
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
        if va is not None and vb is not None: return ONE_L if ((table >> (2 * va + vb)) & 1) else ZERO_L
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
    if wa > wb: tbl = _TBL_MAP[(table, na, nb, 1)]; wa, wb = wb, wa
    else: tbl = _TBL_MAP[(table, na, nb, 0)]
    if tbl == 0: return ZERO_L
    if tbl == 15: return ONE_L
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
            s = _lXOR(c, ai, bi); nc = ZERO_L if last else _lAND(c, ai, bi)
        elif bi == ZERO_L:
            if _hit: _hit("add_b0")
            s = _lXOR(c, ai, carry); nc = ZERO_L if last else _lAND(c, ai, carry)
        elif ai == ZERO_L:
            if _hit: _hit("add_a0")
            s = _lXOR(c, bi, carry); nc = ZERO_L if last else _lAND(c, bi, carry)
        elif carry == ONE_L:
            if _hit: _hit("add_c1")
            s = _lNOT(_lXOR(c, ai, bi)); nc = ZERO_L if last else _lOR(c, ai, bi)
        else:
            if _hit: _hit("add_full")
            t = _lXOR(c, ai, bi); s = _lXOR(c, t, carry)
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
    if k == 1: return [_lNOT(bits[0]), bits[0]]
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
        return [
            _lAND(c, en, _lNOT(bits[0]), allow_neg_out=allow_neg_out),
            _lAND(c, en, bits[0], allow_neg_out=allow_neg_out),
        ]
    kL = k // 2
    L = _lgdec_pow2(c, en, bits[:kL], allow_neg_out=True)
    R = _ldec_pow2(c, bits[kL:], allow_neg_out=True)
    return [_lAND(c, lv, rv, allow_neg_out=allow_neg_out) for rv in R for lv in L]


# ----------------------------------------------------------------------------- Cyclic 3-subset unranking (§3.2)
def ref_cyclic_triple(s, p):
    """Reference cyclic bijection s in [0, C(2^p, 3)) -> ordered pairwise distinct triple (u, v, w) in Z_{2^p}^3."""
    B = 1 << p; h = B >> 1; q = (B - 2) // 3; K_max = q // 2
    a = s & (B - 1); t_v = s >> p; y = t_v >> (p - 1); x = t_v & (h - 1)
    k = (y >> 1) + 1; par = y & 1
    if x < h - k: d1, d2 = y + 1, x + 1
    elif par == 0: d1, d2 = h - k, h - x
    elif x > h - k: d1, d2 = h - k, k + h - x
    else: d1, d2 = h - K_max, K_max + k
    return a, (a + d1) & (B - 1), (a + d1 + d2) & (B - 1)


def build_cyclic_unrank3_into(c, s_l, p, _branch_counts=None):
    """Sole procedure-defined circuit: zero-NOT, zero-ODC cyclic 3-subset unranker for B = 2^p (odd p >= 5)."""
    assert p >= 5 and p % 2 == 1
    B = 1 << p; h = B >> 1; q = (B - 2) // 3; K_max = q // 2

    def _hit(name):
        if _branch_counts is not None: _branch_counts[name] = _branch_counts.get(name, 0) + 1

    a = s_l[:p]; x = s_l[p : 2 * p - 1]; par = s_l[2 * p - 1]; y_hi = s_l[2 * p :]; y = [par] + y_hi
    xpk_lo, c_top = _ladd(c, x[:p - 2], y_hi, p - 2, cin=ONE_L, need_cout=True, _hit=_hit)
    ge_h = _lAND(c, x[p - 2], c_top)
    eq_h_ge = ONE_L
    for bit in xpk_lo: eq_h_ge = _lAND(c, eq_h_ge, _lNOT(bit))
    is_hole_ge = _lAND(c, par, eq_h_ge)
    y_p1, _ = _ladd(c, y, [], q.bit_length(), cin=ONE_L, _hit=_hit)
    y_p1 = y_p1 + [ZERO_L] * ((p - 1) - len(y_p1))
    c4_d1 = h - K_max; d1 = []
    for i in range(p - 1):
        hk_i = _lNOT(y_hi[i]) if i < len(y_hi) else ONE_L
        c4_i = ONE_L if ((c4_d1 >> i) & 1) else ZERO_L
        d1_r = _lMUX(c, is_hole_ge, hk_i, c4_i, _hit=_hit)
        d1.append(_lMUX(c, ge_h, y_p1[i], d1_r, _hit=_hit))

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
        c = Circuit(); s_l = [(c.input(), 0) for _ in range(w_s)]
        _, _, _, s0, s1, s2 = build_cyclic_unrank3_into(c, s_l, p)
        outs = [lit[0] for lit in (s0 + s1 + s2)]
        assert c.count_nots() == 0
        _U_CACHE[p] = c.size(outs)
    return _U_CACHE[p]


def build_query_cyclic(p, t, _branch_counts=None):
    """Complete zero-NOT Query circuit for wy-kb3-1d-tile (odd p >= 5, t >= 2)."""
    assert p >= 5 and p % 2 == 1 and t >= 1
    B = 1 << p; L_blk = 1 << t; m_tot = B * L_blk; H = comb(B, 3); w_s = (H - 1).bit_length()
    c = Circuit()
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


def GR_formula(p, t):
    B = 1 << p; L_blk = 1 << t
    return 3 * B * L_blk - 1


def build_reconstruct(m_tot):
    """Exact (3*m_tot - 1)-gate Reconstruct circuit (0 NOTs, proof.md §3.4)."""
    c = Circuit()
    oh = [c.input() for _ in range(m_tot)]
    a1 = [c.input() for _ in range(m_tot)]
    a2 = [c.input() for _ in range(m_tot)]
    acc = None
    for q in range(m_tot):
        p = c.AND(oh[q], c.XOR(a1[q], a2[q]))
        acc = p if acc is None else c.XOR(acc, p)
    assert c.count_nots() == 0 and c.size([acc]) == 3 * m_tot - 1
    return c, oh, a1, a2, acc


# ----------------------------------------------------------------------------- 1D Four-Russians Transposed Block-Striped Tiling
def chunk_partition(L_blk, K):
    """Balanced K-chunk partition of L_blk coordinates: r_hi chunks of width g_hi = g_lo + 1, then K - r_hi of g_lo."""
    assert 1 <= K <= L_blk // 2
    g_lo = L_blk // K; r_hi = L_blk % K
    return [g_lo + 1] * r_hi + [g_lo] * (K - r_hi)


def QG_formula(L_blk, K):
    widths = chunk_partition(L_blk, K)
    return sum(1 << g for g in widths)


def E_block_bits(B, L_blk, b):
    """Exact number of Stage-1 (U) and Stage-2 (V) target bits indexed by query chunks of block b in [B]."""
    return (comb(b, 2) + comb(B - 1 - b, 2)) * (L_blk ** 2)


def layout_stats_1d(p, t, K, w=W):
    """Exact block counts M_1D, tail_bits, and descending-width power-of-two sub-table counts."""
    B = 1 << p; L_blk = 1 << t
    E_list = [E_block_bits(B, L_blk, b) for b in range(B)]
    r_list = [(E + w - 1) // w for E in E_list]
    M_1D = sum(r_list)
    tail_bits = min(((E - 1) % w) + 1 for E in E_list)
    return E_list, r_list, M_1D, tail_bits


def subtable_layout_1d(p, t, K, w=W):
    """Transposed descending-width power-of-two block-striped layout for T[b, ch, s] (0 addressing gates, proof.md §1.2).
    Each slice s in [r(b)] of T[b, ch] is a standalone power-of-two table of 2^{g_{ch}} blocks; sorting by
    descending g_{ch} with a minimum-tail final slice placed LAST guarantees exact power-of-two base alignment
    for every single sub-table and exact final-block length tail_bits."""
    B = 1 << p; L_blk = 1 << t; widths = chunk_partition(L_blk, K)
    E_list, r_list, M_1D, tail_bits = layout_stats_1d(p, t, K, w=w)
    entries = []
    for ch, gw in enumerate(widths):
        for b in range(B):
            rb = r_list[b]; tb = ((E_list[b] - 1) % w) + 1
            for s in range(rb):
                is_min_tail = 1 if (s == rb - 1 and tb == tail_bits) else 0
                entries.append((-gw, is_min_tail, b, ch, s, 1 << gw, tb if s == rb - 1 else w))
    entries.sort()
    assert entries[-1][1] == 1 and entries[-1][6] == tail_bits
    offsets = {}
    cur = 0
    for _, _, b, ch, s, sz, rec_bits in entries:
        assert cur % sz == 0, f"misaligned subtable ({b},{ch},{s}): cur={cur} sz={sz}"
        offsets[(b, ch, s)] = (cur, sz, rec_bits)
        cur += sz
    QG = QG_formula(L_blk, K)
    assert cur == M_1D * QG and len(entries) == K * M_1D
    return offsets, cur, tail_bits


def GP_1d_formula(p, t, K):
    B = 1 << p; L_blk = 1 << t; H = comb(B, 3); QG = QG_formula(L_blk, K)
    return 2 * H * (L_blk ** 2) * (QG - K - L_blk)


def GA_1d_formula(p, t, K):
    B = 1 << p; L_blk = 1 << t; H = comb(B, 3); m = B * L_blk
    return 2 * K * H * (L_blk ** 2) + 4 * comb(B - 1, 2) * (L_blk ** 2) - m


def build_preprocess_1d_chunk(c, x_wires):
    """Exact 1D subset-XOR preprocessing circuit for a single target bit over g = len(x_wires) database bits.
    Exact gate count: 2^g - 1 - g XOR gates (0 NOTs, proof.md §3.1)."""
    g = len(x_wires)
    out = [ZERO] * (1 << g)
    for j in range(g):
        out[1 << j] = x_wires[j]
    for mask in range(1, 1 << g):
        if mask & (mask - 1):
            lsb = mask & -mask
            out[mask] = c.XOR(out[mask ^ lsb], out[lsb])
    return out


def build_answer_1d(p, t, K):
    """Complete gate-level 1D-tiled Answer_j circuit (Stage 1 U XORs + Stage 2 V XORs + Stage 3 gradient).
    Inputs: fetched_U[(b1, b2, x1, x2, b3, ch3)] (for b1 < b2 < b3),
            fetched_V[(b2, b3, x2, x3, b1, ch1)] (for b1 < b2 < b3),
            q_w[blk * L_blk + xp].
    Exact gate count: GA_1d_formula(p, t, K) (0 NOTs, proof.md §3.3)."""
    B = 1 << p; L_blk = 1 << t; m_tot = B * L_blk
    c = Circuit()
    q_w = [c.input() for _ in range(m_tot)]
    fU = {}
    for b1 in range(B - 2):
        for b2 in range(b1 + 1, B - 1):
            for b3 in range(b2 + 1, B):
                for x1 in range(L_blk):
                    for x2 in range(L_blk):
                        for ch3 in range(K):
                            fU[(b1, b2, x1, x2, b3, ch3)] = c.input()
    fV = {}
    for b2 in range(1, B - 1):
        for b3 in range(b2 + 1, B):
            for b1 in range(b2):
                for x2 in range(L_blk):
                    for x3 in range(L_blk):
                        for ch1 in range(K):
                            fV[(b2, b3, x2, x3, b1, ch1)] = c.input()

    # Stage 1: U[b1, b2, x1, x2] = XOR_{b3 > b2, ch3 in [K]} fU[...]
    U = {}
    for b1 in range(B - 2):
        for b2 in range(b1 + 1, B - 1):
            for x1 in range(L_blk):
                for x2 in range(L_blk):
                    acc = None
                    for b3 in range(b2 + 1, B):
                        for ch3 in range(K):
                            w_in = fU[(b1, b2, x1, x2, b3, ch3)]
                            acc = w_in if acc is None else c.XOR(acc, w_in)
                    U[(b1, b2, x1, x2)] = acc

    # Stage 2: V[b2, b3, x2, x3] = XOR_{b1 < b2, ch1 in [K]} fV[...]
    V = {}
    for b2 in range(1, B - 1):
        for b3 in range(b2 + 1, B):
            for x2 in range(L_blk):
                for x3 in range(L_blk):
                    acc = None
                    for b1 in range(b2):
                        for ch1 in range(K):
                            w_in = fV[(b2, b3, x2, x3, b1, ch1)]
                            acc = w_in if acc is None else c.XOR(acc, w_in)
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
    assert c.count_nots() == 0 and c.size(outs) == GA_1d_formula(p, t, K)
    return c, q_w, fU, fV, outs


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


PARAMS = [(5, 7, 8)]  # Headline: p5_t7_K8 (B = 32, L_blk = 128, K = 8 [g = 16], C = 8,192, L = 22,922)


def verify_cyclic_unrank_exhaustive():
    """EXHAUSTIVE all-valid-input verification (§8.5) of the sole procedure-defined circuit
    build_cyclic_unrank3_into(p = 5) across ALL 4,960 valid inputs + FULL GLOBAL 0-ODC scan + p = 7 orbit check."""
    exh_bc = {}
    p = 5; B = 32; N = comb(B, 3); w_s = (N - 1).bit_length()
    c = Circuit(); s_w = [c.input() for _ in range(w_s)]; s_l = [(w, 0) for w in s_w]
    ub, vb, wb, s0, s1, s2 = build_cyclic_unrank3_into(c, s_l, p, _branch_counts=exh_bc)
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
        assert (u, v, w) == (u_ref, v_ref, w_ref) and len({u, v, w}) == 3
        for blk in range(B):
            assert ((val[s0[blk][0]] >> rk) & 1) == (1 if blk == u else 0)
            assert ((val[s1[blk][0]] >> rk) & 1) == (1 if blk == v else 0)
            assert ((val[s2[blk][0]] >> rk) & 1) == (1 if blk == w else 0)
        seen.add(tuple(sorted((u, v, w))))
    assert len(seen) == N
    g_cnt = _check_odc_domain(c, outs, cols, N, check_global=True)

    # Also verify exact GQ_formula == build_query_cyclic.size on (5, 2) and production (5, 7)
    for t_v in (2, 7):
        cq, _, _, oh, q2 = build_query_cyclic(5, t_v)
        assert cq.count_nots() == 0 and cq.size(oh + q2) == GQ_formula(5, t_v)

    # Exhaustive global ODC on _lgdec_pow2(t = 1..7)
    gd_cnt = 0
    for t_v in range(1, 8):
        cg = Circuit(); en = (cg.input(), 0); bits = [(cg.input(), 0) for _ in range(t_v)]
        outs_g = [lit[0] for lit in _lgdec_pow2(cg, en, bits, allow_neg_out=False)]
        assert cg.count_nots() == 0 and cg.size(outs_g) == GDec(t_v)
        inps_g = [en[0]] + [w for w, _ in bits]; n_g = 1 << (t_v + 1)
        cols_g = {w: sum((1 << x) for x in range(n_g) if (x >> bi) & 1) for bi, w in enumerate(inps_g)}
        gd_cnt += _check_odc_domain(cg, outs_g, cols_g, n_g, check_global=True)

    # Orbit check on p = 7 (B = 128, M = 2,667)
    p7 = 7; B7 = 128; M7 = (B7 - 1) * (B7 - 2) // 6; N7 = comb(B7, 3); w7 = (N7 - 1).bit_length()
    c7 = Circuit(); s7 = [c7.input() for _ in range(w7)]
    ub7, vb7, wb7, s0_7, s1_7, s2_7 = build_cyclic_unrank3_into(c7, [(w, 0) for w in s7], p7)
    assert c7.count_nots() == 0 and c7.size([lit[0] for lit in (s0_7 + s1_7 + s2_7)]) == U_cyclic(7) == 673
    seen7 = set()
    for tv in range(M7):
        rk = (tv << 7) | ((tv * 31) & 127)
        res = c7.evaluate([(rk >> i) & 1 for i in range(w7)], [w for w, _ in (ub7 + vb7 + wb7)])
        u = sum((res[i] ^ ub7[i][1]) << i for i in range(7))
        v = sum((res[7 + i] ^ vb7[i][1]) << i for i in range(7))
        w = sum((res[14 + i] ^ wb7[i][1]) << i for i in range(7))
        assert (u, v, w) == ref_cyclic_triple(rk, 7)
        d1 = (v - u) & 127; d2 = (w - v) & 127; d3 = (u - w) & 127
        assert d1 >= 1 and d2 >= 1 and d3 >= 1 and d1 + d2 + d3 == 128 and d1 < d3 and d2 <= d3
        seen7.add((d1, d2))
    assert len(seen7) == M7
    return N + g_cnt + gd_cnt + M7, exh_bc


def verify_1d_tiling_and_e2e_pir():
    """Verify 1D preprocessing circuit (functional + global ODC on g=2..4 + exact size at g=16),
    transposed power-of-two layout alignment on both small (5,2,2) and production (5,7,8),
    exact 1D-tiled Answer_1d circuit on (5,2,2), full end-to-end 2-server PIR, and global Reconstruct ODC."""
    import random as _random
    rng = _random.Random(20261231)
    checked = 0

    # 1. Exact 1D subset-XOR Preprocess circuit: exhaustive functional + FULL GLOBAL ODC on g = 2, 3, 4; exact size at g = 16!
    for g in (2, 3, 4):
        cp = Circuit(); xw = [cp.input() for _ in range(g)]
        t_out = build_preprocess_1d_chunk(cp, xw)
        outs_nz = [w for m_v, w in enumerate(t_out) if m_v.bit_count() >= 2]
        assert cp.count_nots() == 0 and cp.size(outs_nz) == (1 << g) - 1 - g
        N_g = 1 << g
        cols_p = {w: sum((1 << xv) for xv in range(N_g) if (xv >> bi) & 1) for bi, w in enumerate(xw)}
        val_p = _eval_all_sliced(cp, cols_p, N_g)
        for mask in range(1, 1 << g):
            want = 0
            for xv in range(N_g):
                if (xv & mask).bit_count() & 1: want |= (1 << xv)
            assert val_p[t_out[mask]] == want
        checked += _check_odc_domain(cp, outs_nz, cols_p, N_g, check_global=True)
    # Exact production chunk width g = 16 gate count (65,519 XOR gates, 0 NOTs)
    cp16 = Circuit(); xw16 = [cp16.input() for _ in range(16)]
    t16 = build_preprocess_1d_chunk(cp16, xw16)
    outs16 = [w for m_v, w in enumerate(t16) if m_v.bit_count() >= 2]
    assert cp16.count_nots() == 0 and cp16.size(outs16) == (1 << 16) - 1 - 16 == 65519
    checked += 65519

    # 2. Transposed descending-width power-of-two layout alignment on small (5, 2, 2) and production (5, 7, 8)!
    for p_v, t_v, K_v in ((5, 2, 2), (5, 7, 8)):
        offs, tot_blks, tb = subtable_layout_1d(p_v, t_v, K_v)
        _, _, M1D, tb_ref = layout_stats_1d(p_v, t_v, K_v)
        assert tot_blks == M1D * QG_formula(1 << t_v, K_v) and tb == tb_ref
        checked += len(offs)

    # 3. Complete gate-level 1D-tiled Answer_1d(5, 2, 2) + full End-to-End 2-Server PIR + Reconstruct global ODC!
    p_s, t_s, K_s = 5, 2, 2; B_s = 32; Lb_s = 4; m_s = 128; H_s = comb(B_s, 3); n0_s = H_s * (Lb_s ** 3)
    widths_s = chunk_partition(Lb_s, K_s)  # [2, 2]
    starts_s = [0, 2]
    cq, idx_w, u_w, oh_q, q2_q = build_query_cyclic(p_s, t_s)
    ca, q_a, fU, fV, outs_a = build_answer_1d(p_s, t_s, K_s)
    cr, oh_r, a1_r, a2_r, out_r = build_reconstruct(m_s)
    assert ca.size(outs_a) == GA_1d_formula(p_s, t_s, K_s)
    assert cr.size([out_r]) == GR_formula(p_s, t_s)

    # Build sparse non-trivial DB of n0_s = 317,440 bits (map sorted triples to cyclic indices)
    triple_src = {}
    for s in range(H_s):
        u, v, w_v = ref_cyclic_triple(s, p_s)
        ordered = sorted([(u, 0), (v, 1), (w_v, 2)])
        triple_src[(ordered[0][0], ordered[1][0], ordered[2][0])] = (s, (ordered[0][1], ordered[1][1], ordered[2][1]))
    db = bytearray(rng.randrange(2) for _ in range(n0_s))

    def db_at(b1, b2, b3, x1, x2, x3):
        s, (p0, p1, p2) = triple_src[(b1, b2, b3)]
        coords = [0, 0, 0]; coords[p0] = x1; coords[p1] = x2; coords[p2] = x3
        return db[((s * Lb_s + coords[2]) * Lb_s + coords[1]) * Lb_s + coords[0]]

    # Precompute 1D tables T_U and T_V via exact subset XOR over chunks of width 2!
    n_t = 16; test_idxs = [0, 1, 63, 64, n0_s - 1] + [rng.randrange(n0_s) for _ in range(n_t - 5)]
    test_u = [rng.getrandbits(m_s) for _ in range(n_t)]
    cols_q = {w: sum((1 << k) for k in range(n_t) if (test_idxs[k] >> bi) & 1) for bi, w in enumerate(idx_w)}
    for j, w in enumerate(u_w): cols_q[w] = sum((1 << k) for k in range(n_t) if (test_u[k] >> j) & 1)
    val_q = _eval_all_sliced(cq, cols_q, n_t)

    # Extract q1 (u_w) and q2 (val_q[q2_q]) per execution, simulate exact 1D table lookup -> feed compiled Answer_1d!
    q1_vecs = [[(test_u[k] >> j) & 1 for j in range(m_s)] for k in range(n_t)]
    q2_vecs = [[(val_q[q2_q[j]] >> k) & 1 for j in range(m_s)] for k in range(n_t)]

    def eval_answer_1d_batch(q_vecs):
        cols_a = {q_a[j]: sum((1 << k) for k in range(n_t) if q_vecs[k][j]) for j in range(m_s)}
        # Precompute chunk query masks q_chunk[k][b][ch]
        qc = [[[sum(q_vecs[k][b * Lb_s + starts_s[ch] + o] << o for o in range(widths_s[ch]))
                for ch in range(K_s)] for b in range(B_s)] for k in range(n_t)]
        for (b1, b2, x1, x2, b3, ch3), wire in fU.items():
            # 1D table lookup T_U[b3, ch3][v] for this (b1, b2, x1, x2)
            tbl = [0, db_at(b1, b2, b3, x1, x2, starts_s[ch3]), db_at(b1, b2, b3, x1, x2, starts_s[ch3] + 1), 0]
            tbl[3] = tbl[1] ^ tbl[2]
            cols_a[wire] = sum((1 << k) for k in range(n_t) if tbl[qc[k][b3][ch3]])
        for (b2, b3, x2, x3, b1, ch1), wire in fV.items():
            tbl = [0, db_at(b1, b2, b3, starts_s[ch1], x2, x3), db_at(b1, b2, b3, starts_s[ch1] + 1, x2, x3), 0]
            tbl[3] = tbl[1] ^ tbl[2]
            cols_a[wire] = sum((1 << k) for k in range(n_t) if tbl[qc[k][b1][ch1]])
        return _eval_all_sliced(ca, cols_a, n_t)

    val_a1 = eval_answer_1d_batch(q1_vecs)
    val_a2 = eval_answer_1d_batch(q2_vecs)
    cols_r = {}
    for j in range(m_s):
        cols_r[oh_r[j]] = val_q[oh_q[j]]; cols_r[a1_r[j]] = val_a1[outs_a[j]]; cols_r[a2_r[j]] = val_a2[outs_a[j]]
    val_r = _eval_all_sliced(cr, cols_r, n_t)
    assert val_r[out_r] == sum((1 << k) for k in range(n_t) if db[test_idxs[k]])
    checked += n_t + ca.size(outs_a)

    # 4. Honest-execution FULL GLOBAL ODC check on Reconstruct(64) [191 gates]
    cr64, oh64, a1_64, a2_64, out64 = build_reconstruct(64)
    samples = []
    def add_h(Q, u_m, mon):
        oh_v = (1 << Q[0]) | (1 << Q[1]) | (1 << Q[2]); q2_m = u_m ^ oh_v; a1_v = 0; a2_v = 0
        if mon is not None:
            e0, e1, e2 = mon
            for qm, tgt in ((u_m, 1), (q2_m, 2)):
                v0, v1, v2 = (qm >> e0) & 1, (qm >> e1) & 1, (qm >> e2) & 1
                rm = ((v1 & v2) << e0) | ((v0 & v2) << e1) | ((v0 & v1) << e2)
                if tgt == 1: a1_v = rm
                else: a2_v = rm
        samples.append((oh_v, a1_v, a2_v))
    for blk in range(32):
        for xp in (0, 1):
            qp = 2 * blk + xp; b2 = ((blk + 1) & 31) * 2; b3 = ((blk + 2) & 31) * 2; b4 = ((blk + 3) & 31) * 2 + xp
            Q = (qp, b2, b3); oh_m = (1 << qp) | (1 << b2) | (1 << b3)
            add_h(Q, 0, None); add_h(Q, 0, Q); add_h(Q, oh_m, Q); add_h(Q, (1 << b2) | (1 << b3), Q)
            add_h(Q, (1 << qp) | (1 << b2), (qp, b2, b4)); add_h(Q, (1 << b3), (qp, b2, b4))
    cols_64 = {w: 0 for w in oh64 + a1_64 + a2_64}
    for si, (oh_v, a1_v, a2_v) in enumerate(samples):
        bit = 1 << si
        for j in range(64):
            if (oh_v >> j) & 1: cols_64[oh64[j]] |= bit
            if (a1_v >> j) & 1: cols_64[a1_64[j]] |= bit
            if (a2_v >> j) & 1: cols_64[a2_64[j]] |= bit
    checked += _check_odc_domain(cr64, [out64], cols_64, len(samples), check_global=True)
    return checked


def branch_coverage_report(exh_bc):
    par_bc = {}
    for p_v, _, _ in PARAMS:
        B = 1 << p_v; w_s = (comb(B, 3) - 1).bit_length()
        c = Circuit(); s_l = [(c.input(), 0) for _ in range(w_s)]
        build_cyclic_unrank3_into(c, s_l, p_v, _branch_counts=par_bc)
    missing = sorted(set(par_bc) - set(exh_bc))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    return [{"branch": nm, "exhaustive_small_firings": exh_bc.get(nm, 0), "params_firings": par_bc.get(nm, 0)}
            for nm in sorted(set(exh_bc) | set(par_bc))]


# ----------------------------------------------------------------------------- Exact cost points & §9 native_points() interface
def point(p, t, K, w=W):
    """Exact native-point record in rules.md §9 representation."""
    assert p >= 5 and p % 2 == 1 and t >= 2 and 1 <= K <= (1 << (t - 1))
    B = 1 << p; L_blk = 1 << t; m = B * L_blk; H = comb(B, 3); n0 = H * (L_blk ** 3)
    _, _, M_1D, tail_bits = layout_stats_1d(p, t, K, w=w)
    QG = QG_formula(L_blk, K)
    S = (M_1D * QG - 1) * w + tail_bits
    R = K * M_1D
    U = 2 * K * H * (L_blk ** 2)
    GA = GA_1d_formula(p, t, K)
    GP = GP_1d_formula(p, t, K)
    GQ = GQ_formula(p, t)
    GR = GR_formula(p, t)
    srv = {"S": S, "R": R, "B": R, "U": U, "GA": GA, "GP": GP, "Cq": m, "Ca": m}
    return {
        "id": f"p{p}_t{t}_K{K}",
        "family": "woodruff-yekhanin-1d-tile",
        "variant": "wy-kb3-1d-tile",
        "params": {"p": p, "B": B, "t": t, "L_blk": L_blk, "K": K, "w": w},
        "n0": n0,
        "servers": [dict(srv), dict(srv)],
        "GQ": GQ,
        "GR": GR,
        "kc": "perfect",
        "kp": "perfect",
    }


def native_points(grid_sizes=None, cap=None, w=W):
    """Required rules.md §9 native_points() export."""
    return [point(p, t, K, w=w) for p, t, K in PARAMS]


def nominations():
    return [{"kind": "pad", "n": str(10 ** 10), "x": "p5_t7_K8"}]


def small_case_test():
    """Required rules.md §8.5/§9 small_case_test() export."""
    n_unr, exh_bc = verify_cyclic_unrank_exhaustive()
    n_1d = verify_1d_tiling_and_e2e_pir()
    bc = branch_coverage_report(exh_bc)
    return {
        "mode": "small_case_test",
        "passed": True,
        "scheme": "wy-kb3-1d-tile",
        "branches_covered": True,
        "branch_count": len(bc),
        "exhaustive_unrank_and_global_odc": n_unr,
        "tiling_1d_and_e2e_checks": n_1d,
        "headline_u_cyclic": U_cyclic(5),
        "headline_gq": GQ_formula(5, 7),
        "headline_gr": GR_formula(5, 7),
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
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    main()
