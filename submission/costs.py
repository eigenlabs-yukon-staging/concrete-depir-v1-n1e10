"""Cost script: Minimum-Communication Cyclic-Orbit K_{6k+4}^(3) Woodruff-Yekhanin 2-server PIR
(wy-k3-cyclic-6kp4, rules.md rev 6.4).

Standard library only, exact integers, deterministic.
For every pair of integers (p, k) with p >= 4 and 2^(p - 1) <= k <= floor((2^(p + 1) - 3) / 3),
putting B = 6*k + 4, h = 3*k + 2, hm1 = h - 1 = 3*k + 1, q = 2*k + 1, H = C(B, 3) = B * hm1 * q,
n_0 = H (L_blk = 1), block size w = 32,768:
  - Because B = 6*k + 4 == 1 (mod 3), gcd(B, 3) = 1 so Z_B acts freely on all C(B, 3) 3-subsets of Z_B,
    decomposing them into M(B) = (B - 1)*(B - 2)/6 = hm1 * q orbits — an EXACT hm1 x q rectangle with
    ZERO holes and ZERO remainder!
  - Pairing rows d_1 = 2r (r - 1 empty slots) and d_1 = 2r + 1 (r empty slots) gives (r - 1) + r = 2r - 1
    slots matching Right-piece row d_1 = h - r identically, yielding a 3-case, zero-hole closed-form bijection
    (a, x, y) in [B] x [hm1] x [q] -> (u, v, w) = (a, (a + d_1) mod B, (a + d_{12}) mod B).
  - Canonical MSB-first restoring constant-divisor division build_divmod_const_clean extracts (a, x, y) from
    i in [0, H) with zero division for y, followed by zero-NOT, zero-ODC core_6kp4, carry-reuse add_mod_B,
    and balanced split-half one-hot decoders build_onehot_gen_clean(B).
  - Per server (both identical):
      S = n_0,  R = B_blk = ceil(n_0 / 32768),  U = n_0,
      GA = 4 * n_0 + 4 * C(B - 1, 2) - B,
      GP = 0,  Cq = B,  Ca = B
    Client:
      GQ = GQ_6kp4(k) (exact reachable gate count of build_query_6kp4(k), 0 standalone NOTs),
      GR = 3 * B - 1
    Errors: perfect correctness (kc = p), perfect one-server privacy (kp = p).

Headline point at n = 10^10 bits: k652_B3916 (p = 10, k = 652, B = 3,916, n_0 = C(3916, 3) = 10,001,013,660, pad):
  C = 7,832 (exact degree-3 F_2 minimum: C(3915, 3) < 10^10 < C(3916, 3)!),
  W = 50,035,720,320, S = P = 10,001,013,660, L = 37,225 (GQ = 25,478, GR = 11,747).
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


# ----------------------------------------------------------------------------- Signed-literal engine (0 NOTs)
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


def _ladd_clean(c, a, b, width, cin=ZERO_L, need_cout=False, _hit=None):
    """Exact zero-ODC ripple adder folding ZERO_L and ONE_L in a, b, cin cleanly."""
    out = []; carry = cin
    for i in range(width):
        ai = a[i] if i < len(a) else ZERO_L
        bi = b[i] if i < len(b) else ZERO_L
        last = (i == width - 1) and not need_cout
        vars_ = []; ones = 0
        for lit in (ai, bi, carry):
            if lit == ZERO_L: continue
            elif lit == ONE_L: ones += 1
            else: vars_.append(lit)
        if len(vars_) == 0:
            if _hit: _hit("add_v0")
            out.append(ONE_L if (ones & 1) else ZERO_L)
            carry = ZERO_L if last else (ONE_L if ones >= 2 else ZERO_L)
        elif len(vars_) == 1:
            if _hit: _hit(f"add_v1_o{ones}")
            v = vars_[0]
            out.append(_lNOT(v) if (ones & 1) else v)
            carry = ZERO_L if last else (ZERO_L if ones == 0 else (v if ones == 1 else ONE_L))
        elif len(vars_) == 2:
            if _hit: _hit(f"add_v2_o{ones}")
            u, v = vars_
            if ones == 0: out.append(_lXOR(c, u, v)); carry = ZERO_L if last else _lAND(c, u, v)
            else: out.append(_lNOT(_lXOR(c, u, v))); carry = ZERO_L if last else _lOR(c, u, v)
        else:
            if _hit: _hit("add_v3")
            u, v, w = vars_; t = _lXOR(c, u, v); out.append(_lXOR(c, t, w))
            carry = ZERO_L if last else _lOR(c, _lAND(c, u, v), _lAND(c, t, w))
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
        if carry == ZERO_L: carry = a[i] if kb else ZERO_L
        elif carry == ONE_L: carry = ONE_L if kb else a[i]
        else:
            if _hit: _hit("ge_k1" if kb else "ge_k0")
            carry = _lOR(c, a[i], carry) if kb else _lAND(c, a[i], carry)
    return carry


# ----------------------------------------------------------------------------- Arithmetic & decoder sub-modules (§3.2)
def build_divmod_const_clean(c, x_lits, D, max_x, _hit=None):
    """Canonical MSB-first restoring divmod(X, D) for integer D >= 2, 0 <= X <= max_x (proof.md §3.2a).
    Maintains exact canonical invariant 0 <= rem < d_odd at EVERY step via carry-reuse subtraction."""
    assert D >= 2 and max_x >= 0
    s = (D & -D).bit_length() - 1; d_odd = D >> s
    lo = x_lits[:s]; hi = x_lits[s:]; max_hi = max_x >> s
    if d_odd == 1: return hi, lo
    w_d = (d_odd - 1).bit_length(); rem = []; hi_rem = 0; q_msb = []
    for j in range(len(hi) - 1, -1, -1):
        cand = [hi[j]] + rem; hi_cand = min(2 * hi_rem + 1, max_hi >> j)
        w_c = hi_cand.bit_length(); cand = cand[:w_c]
        if hi_cand < d_odd:
            if _hit: _hit("dm_skip")
            rem = cand; hi_rem = hi_cand; continue
        neg_d = (1 << w_c) - d_odd; carries = []; carry = ZERO_L
        for b in range(w_c):
            carries.append(carry); kb = (neg_d >> b) & 1
            if carry == ZERO_L: carry = cand[b] if kb else ZERO_L
            elif carry == ONE_L: carry = ONE_L if kb else cand[b]
            else:
                if _hit: _hit("dm_c1" if kb else "dm_c0")
                carry = _lOR(c, cand[b], carry) if kb else _lAND(c, cand[b], carry)
        q_j = carry; q_msb.append(q_j); max_sub = hi_cand - d_odd
        new_rem = []; w_out = min(w_d, w_c)
        for b in range(w_out):
            if max_sub < (1 << b):
                if _hit: _hit("dm_sub_zero")
                new_rem.append(_lAND(c, _lNOT(q_j), cand[b]))
            else:
                if _hit: _hit("dm_sub_xor")
                kb = (neg_d >> b) & 1
                diff = _lNOT(carries[b]) if kb else carries[b]
                new_rem.append(_lXOR(c, cand[b], _lAND(c, q_j, diff)))
        rem = new_rem; hi_rem = d_odd - 1
    return list(reversed(q_msb)), lo + rem


def build_add_mod_B_clean(c, a_bits, d_bits, B, max_d, _hit=None):
    """Exact zero-ODC carry-reuse (a + d) mod B for a in [0, B - 1], d in [1, max_d], max_d < B (proof.md §3.2c)."""
    w_B = (B - 1).bit_length(); w_s = (B - 1 + max_d).bit_length()
    s, _ = _ladd_clean(c, a_bits, d_bits, w_s, cin=ZERO_L, need_cout=False, _hit=_hit)
    neg_B = (1 << w_s) - B; carries = []; carry = ZERO_L
    for i in range(w_s):
        carries.append(carry); kb = (neg_B >> i) & 1
        if carry == ZERO_L: carry = s[i] if kb else ZERO_L
        elif carry == ONE_L: carry = ONE_L if kb else s[i]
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
    """Exact zero-GLOBAL-ODC balanced split-half one-hot decoder for x in [0, m) (proof.md §3.2c)."""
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
            for lo_idx in range(step): out.append(_lAND(c, L[lo_idx], rv, allow_neg_out=allow_neg_out))
        elif lim == 1:
            if _hit: _hit("oh_rem1")
            out.append(rv)
        else:
            if _hit: _hit("oh_rem_gt1")
            lw = (lim - 1).bit_length()
            def _gated(b_sub, en, cnt):
                if cnt == 1:
                    if _hit: _hit("oh_gated_cnt1")
                    return [en]
                if cnt == 2:
                    if _hit: _hit("oh_gated_cnt2")
                    return [_lAND(c, en, _lNOT(b_sub[0]), allow_neg_out=allow_neg_out),
                            _lAND(c, en, b_sub[0], allow_neg_out=allow_neg_out)]
                ws = (cnt - 1).bit_length(); half = 1 << (ws - 1)
                if _hit: _hit("oh_gated_rec_rem1" if (cnt - half) == 1 else "oh_gated_rec_gt1")
                en_lo = _lAND(c, en, _lNOT(b_sub[ws - 1]), allow_neg_out=True)
                en_hi = _lAND(c, en, b_sub[ws - 1], allow_neg_out=(allow_neg_out or (cnt - half) > 1))
                return (_gated(b_sub[:ws - 1], en_lo, half)
                        + _gated(b_sub[:(cnt - half - 1).bit_length()] if cnt - half > 1 else [], en_hi, cnt - half))
            out.extend(_gated(bits[:lw], rv, lim))
    return out


# ----------------------------------------------------------------------------- Cyclic 6k+4 bijection, Query, Answer, Reconstruct
def _check_param_range(p_exp, k_param):
    assert p_exp >= 4
    lo_k = 1 << (p_exp - 1)
    hi_k = ((1 << (p_exp + 1)) - 3) // 3
    assert lo_k <= k_param <= hi_k, f"k={k_param} outside [{lo_k}, {hi_k}] for p={p_exp}"


def ref_core_6kp4(x, y, k_param):
    """Exact 3-case zero-hole cyclic bijection (x, y) in [0, 3k+1) x [0, 2k+1) -> (d1, d12) for B = 6k + 4."""
    h = 3 * k_param + 2; hm1 = h - 1; y_hi = y >> 1; par = y & 1
    if x + y_hi < hm1:
        d1, d2 = y + 1, x + 1
    elif par == 0:
        d1, d2 = h - y_hi, hm1 - x
    else:
        d1, d2 = h - 1 - y_hi, (y_hi + 1) + hm1 - x
    return d1, d1 + d2


def ref_cyclic_triple_6kp4(idx, k_param):
    """Reference cyclic bijection idx in [0, C(6k+4, 3)) -> ordered pairwise distinct triple (u, v, w) in Z_{6k+4}^3."""
    B = 6 * k_param + 4; hm1 = 3 * k_param + 1
    i1, a = divmod(idx, B)
    y, x = divmod(i1, hm1)
    d1, d12 = ref_core_6kp4(x, y, k_param)
    return a, (a + d1) % B, (a + d12) % B


def build_core_6kp4(c, x_bits, y_bits, p_exp, k_param, _hit=None):
    """Exact zero-NOT, zero-ODC 3-case cyclic gap core (x, y) -> (d1, d12) for B = 6*k + 4 (proof.md §3.2b)."""
    _check_param_range(p_exp, k_param)
    B = 6 * k_param + 4; h = 3 * k_param + 2; hm1 = h - 1
    w_d1 = hm1.bit_length(); w_d12 = (4 * k_param + 2).bit_length()
    par = y_bits[0]; y_hi = y_bits[1:]
    xpy, _ = _ladd_clean(c, x_bits, y_hi, (4 * k_param).bit_length(), _hit=_hit)
    ge_hm1 = _lge_const(c, xpy, hm1, _hit=_hit)
    y_p1, _ = _ladd_const(c, y_bits, 1, (2 * k_param + 1).bit_length(), _hit=_hit)

    lo_d1r, hi_d1r = 2 * k_param + 2, 3 * k_param + 1
    w_d1r_var = (lo_d1r ^ hi_d1r).bit_length()
    ny_hi = [_lNOT(y_hi[i] if i < len(y_hi) else ZERO_L) for i in range(w_d1r_var)]
    h_lits = [ONE_L if ((h >> i) & 1) else ZERO_L for i in range(w_d1r_var)]
    d1_r_lo, _ = _ladd_clean(c, ny_hi, h_lits, w_d1r_var, cin=_lNOT(par), _hit=_hit)
    d1_r = d1_r_lo + [ONE_L if ((lo_d1r >> i) & 1) else ZERO_L for i in range(w_d1r_var, w_d1)]
    d1 = [_lMUX(c, ge_hm1, y_p1[i] if i < len(y_p1) else ZERO_L, d1_r[i], _hit=_hit) for i in range(w_d1)]

    d12_c1, _ = _ladd_clean(c, y_p1, x_bits, w_d12, cin=ONE_L, _hit=_hit)
    lo_x0, hi_x0 = 3 * k_param + 1, 4 * k_param
    lo_x1, hi_x1 = 2 * k_param + 2, 3 * k_param
    w_x0_var = (lo_x0 ^ hi_x0).bit_length(); w_x1_var = (lo_x1 ^ hi_x1).bit_length()
    lo_d12r, hi_d12r = 2 * k_param + 3, 4 * k_param + 1
    w_d12r_var = (lo_d12r ^ hi_d12r).bit_length()
    p_top = p_exp + 1
    assert w_d12r_var == p_top + 1 and ((B >> p_exp) & 3) == 3
    sub_t = []
    for i in range(p_top):
        v0 = xpy[i] if i < w_x0_var else (ONE_L if ((lo_x0 >> i) & 1) else ZERO_L)
        v1 = x_bits[i] if i < w_x1_var else (ONE_L if ((lo_x1 >> i) & 1) else ZERO_L)
        sub_t.append(_lMUX(c, par, v0, v1, _hit=_hit))
    d12_r_lo, c_pm1 = _lconst_sub(c, B - 1, sub_t[:p_top - 1], p_top - 1, need_cout=True, _hit=_hit)
    bit_pm1 = _lXOR(c, _lNOT(sub_t[p_top - 1]), _lNOT(c_pm1))
    bit_p = _lAND(c, par, c_pm1)
    d12_r = d12_r_lo + [bit_pm1, bit_p] + [ONE_L if ((lo_d12r >> i) & 1) else ZERO_L for i in range(w_d12r_var, w_d12)]
    d12 = [_lMUX(c, ge_hm1, d12_c1[i], d12_r[i], _hit=_hit) for i in range(w_d12)]
    return d1, d12


def _build_unrank_6kp4_into(c, iw, p_exp, k_param, _branch_counts=None):
    """Shared zero-NOT index-only Unrank circuit i in [0, C(6k+4, 3)) -> oh (0 coin inputs, proof.md §3.2)."""
    _check_param_range(p_exp, k_param)
    B = 6 * k_param + 4; h = 3 * k_param + 2; hm1 = h - 1; q = 2 * k_param + 1
    H = comb(B, 3); assert H == B * hm1 * q

    def _hit(nm):
        if _branch_counts is not None: _branch_counts[nm] = _branch_counts.get(nm, 0) + 1

    i1, a_bits = build_divmod_const_clean(c, [(w, 0) for w in iw], B, H - 1, _hit=_hit)
    y_bits, x_bits = build_divmod_const_clean(c, i1, hm1, hm1 * q - 1, _hit=_hit)
    d1, d12 = build_core_6kp4(c, x_bits, y_bits, p_exp, k_param, _hit=_hit)
    v_bits = build_add_mod_B_clean(c, a_bits, d1, B, hm1, _hit=_hit)
    w_bits = build_add_mod_B_clean(c, a_bits, d12, B, 4 * k_param + 2, _hit=_hit)
    sel0 = build_onehot_gen_clean(c, a_bits, B, allow_neg_out=False, _hit=_hit)
    sel1 = build_onehot_gen_clean(c, v_bits, B, allow_neg_out=False, _hit=_hit)
    sel2 = build_onehot_gen_clean(c, w_bits, B, allow_neg_out=False, _hit=_hit)
    oh = [_lOR(c, _lOR(c, sel0[blk], sel1[blk]), sel2[blk], allow_neg_out=False)[0] for blk in range(B)]
    assert c.count_nots() == 0
    return oh


def build_unrank_6kp4(p_exp, k_param, _branch_counts=None):
    """Procedure-defined index-only Unrank circuit i in [0, H) -> oh (0 coin inputs, proof.md §3.2)."""
    B = 6 * k_param + 4; H = comb(B, 3)
    c = Circuit()
    iw = [c.input() for _ in range((H - 1).bit_length())]
    oh = _build_unrank_6kp4_into(c, iw, p_exp, k_param, _branch_counts=_branch_counts)
    return c, iw, oh


def build_query_6kp4(p_exp, k_param, _branch_counts=None):
    """Complete zero-NOT Query circuit = build_unrank_6kp4 + disjoint B XOR coin-masking layer (proof.md §3.2)."""
    B = 6 * k_param + 4; H = comb(B, 3)
    c = Circuit()
    iw = [c.input() for _ in range((H - 1).bit_length())]
    uw = [c.input() for _ in range(B)]
    oh = _build_unrank_6kp4_into(c, iw, p_exp, k_param, _branch_counts=_branch_counts)
    q2 = [c.XOR(uw[blk], oh[blk]) for blk in range(B)]
    assert c.count_nots() == 0
    return c, iw, uw, oh, q2


_GQ_UNRANK_CACHE = {}


def GQ_unrank_6kp4(p_exp, k_param):
    """Procedure-defined gate count of the index-only circuit build_unrank_6kp4(p_exp, k_param)."""
    key = (p_exp, k_param)
    if key not in _GQ_UNRANK_CACHE:
        c, _, oh = build_unrank_6kp4(p_exp, k_param)
        _GQ_UNRANK_CACHE[key] = c.size(oh)
    return _GQ_UNRANK_CACHE[key]


def GQ_6kp4(p_exp, k_param):
    """Exact total Query gate count: GQ_unrank(p_exp, k_param) + B (disjoint coin-masking XOR layer, proof.md §3.2)."""
    B = 6 * k_param + 4
    return GQ_unrank_6kp4(p_exp, k_param) + B


def GA_formula(k_param):
    B = 6 * k_param + 4; n0 = comb(B, 3)
    return 4 * n0 + 4 * comb(B - 1, 2) - B


def GR_formula(k_param):
    B = 6 * k_param + 4
    return 3 * B - 1


def build_answer_6kp4(k_param):
    """Exact 3-stage factored gradient Answer_j circuit for B = 6*k + 4, L_blk = 1 (0 NOTs, proof.md §3.3)."""
    B = 6 * k_param + 4; H = comb(B, 3)
    c = Circuit()
    x_w = [c.input() for _ in range(H)]
    q_w = [c.input() for _ in range(B)]
    triple_src = {}
    for idx in range(H):
        u, v, w_v = ref_cyclic_triple_6kp4(idx, k_param)
        triple_src[tuple(sorted((u, v, w_v)))] = idx
    assert len(triple_src) == H

    U = {}
    for b1 in range(B - 2):
        for b2 in range(b1 + 1, B - 1):
            acc = None
            for b3 in range(b2 + 1, B):
                prod = c.AND(x_w[triple_src[(b1, b2, b3)]], q_w[b3])
                acc = prod if acc is None else c.XOR(acc, prod)
            U[(b1, b2)] = acc

    V = {}
    for b2 in range(1, B - 1):
        for b3 in range(b2 + 1, B):
            acc = None
            for b1 in range(b2):
                prod = c.AND(x_w[triple_src[(b1, b2, b3)]], q_w[b1])
                acc = prod if acc is None else c.XOR(acc, prod)
            V[(b2, b3)] = acc

    outs = []
    for blk in range(B):
        acc = None
        for b2 in range(blk + 1, B - 1):
            prod = c.AND(U[(blk, b2)], q_w[b2])
            acc = prod if acc is None else c.XOR(acc, prod)
        if blk <= B - 2:
            for b1 in range(blk):
                prod = c.AND(U[(b1, blk)], q_w[b1])
                acc = prod if acc is None else c.XOR(acc, prod)
        for b2 in range(1, blk):
            prod = c.AND(V[(b2, blk)], q_w[b2])
            acc = prod if acc is None else c.XOR(acc, prod)
        outs.append(acc)
    assert c.count_nots() == 0 and c.size(outs) == GA_formula(k_param)
    return c, x_w, q_w, outs


def build_reconstruct(B):
    """Exact (3*B - 1)-gate Reconstruct circuit (0 NOTs, proof.md §3.4)."""
    c = Circuit()
    oh = [c.input() for _ in range(B)]
    a1 = [c.input() for _ in range(B)]
    a2 = [c.input() for _ in range(B)]
    acc = None
    for q in range(B):
        p = c.AND(oh[q], c.XOR(a1[q], a2[q]))
        acc = p if acc is None else c.XOR(acc, p)
    assert c.count_nots() == 0 and c.size([acc]) == 3 * B - 1
    return c, oh, a1, a2, acc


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


PARAMS = [(10, 652)]  # Headline: k652_B3916 (p = 10, k = 652, B = 3,916, C = 7,832, L = 37,225)


def verify_exhaustive_unrank():
    """EXHAUSTIVE all-valid-input verification (§8.5) of the procedure-defined index-only circuit
    build_unrank_6kp4(p_exp, k_param) (inputs strictly i in [0, H), ZERO coin inputs) over EVERY SINGLE
    valid input i in {0, ..., H - 1} for four small parameter sets covering 100% of PARAMS branches
    (including recursive _gated cnt > 2 branches of build_onehot_gen_clean):
      - (p=4, k=9)  [B=58]:  ALL  30,856 inputs + EXHAUSTIVE 0-ODC scan over ALL 30,856 inputs!
      - (p=5, k=17) [B=106]: ALL 192,920 inputs!
      - (p=5, k=18) [B=112]: ALL 227,920 inputs!
      - (p=5, k=19) [B=118]: ALL 266,916 inputs (B % 8 == 6 -> exercises _gated recursive cnt > 2)!
    Total: 718,612 exhaustive all-valid-input evaluations (100% of every input domain, zero sampling)."""
    exh_bc = {}
    total_evals = 0
    BATCH = 32768
    for p_e, k_p in ((4, 9), (5, 17), (5, 18), (5, 19)):
        B = 6 * k_p + 4; hm1 = 3 * k_p + 1; q = 2 * k_p + 1; H = comb(B, 3)
        cu, iw, oh = build_unrank_6kp4(p_e, k_p, _branch_counts=exh_bc)
        assert cu.count_nots() == 0 and cu.size(oh) == GQ_unrank_6kp4(p_e, k_p)
        # Verify exact additive decomposition GQ = GQ_unrank + B
        cq_chk, _, _, oh_c, q2_c = build_query_6kp4(p_e, k_p)
        assert cq_chk.size(oh_c + q2_c) == GQ_unrank_6kp4(p_e, k_p) + B == GQ_6kp4(p_e, k_p)
        tri_u = [0] * H; tri_v = [0] * H; tri_w = [0] * H
        idx_c = 0
        for y in range(q):
            for x in range(hm1):
                d1, d12 = ref_core_6kp4(x, y, k_p)
                for a in range(B):
                    tri_u[idx_c] = a
                    tri_v[idx_c] = (a + d1) % B
                    tri_w[idx_c] = (a + d12) % B
                    idx_c += 1
        assert idx_c == H
        seen_tri = set()
        for st_i in range(0, H, BATCH):
            en_i = min(H, st_i + BATCH); n_vec = en_i - st_i; mk = (1 << n_vec) - 1
            cols = {}
            for bi, w in enumerate(iw):
                half = 1 << bi; step = half << 1
                if step <= n_vec:
                    blk = ((1 << half) - 1) << half
                    full = _rep_bits(blk, step, (n_vec + step) // step + 1)
                    cols[w] = (full >> (st_i & (step - 1))) & mk
                else:
                    col = 0; pos = 0
                    while pos < n_vec:
                        iv = st_i + pos
                        run_len = min(n_vec - pos, half - (iv & (half - 1)))
                        if (iv >> bi) & 1: col |= ((1 << run_len) - 1) << pos
                        pos += run_len
                    cols[w] = col
            val = _eval_all_sliced(cu, cols, n_vec)
            want = [0] * B
            for loc_i, rk in enumerate(range(st_i, en_i)):
                bit = 1 << loc_i
                u, v, w_v = tri_u[rk], tri_v[rk], tri_w[rk]
                want[u] |= bit; want[v] |= bit; want[w_v] |= bit
                seen_tri.add(tuple(sorted((u, v, w_v))))
            for blk in range(B):
                assert val[oh[blk]] == want[blk]
            total_evals += n_vec
        assert len(seen_tri) == H
        if k_p == 9:
            # EXHAUSTIVE 0-ODC scan over ALL 30,856 inputs of build_unrank_6kp4(4, 9)!
            cols_o = {w: sum((1 << rk) for rk in range(H) if (rk >> bi) & 1) for bi, w in enumerate(iw)}
            _check_odc_domain(cu, oh, cols_o, H, check_global=False)
    return total_evals, exh_bc


def verify_e2e_pir_and_headline_odcs():
    """Verify exact Answer gate count, end-to-end 2-server PIR, global Reconstruct ODCs on (p=4, k=9 [B=58]),
    and zero-ODC sub-module audits on production (p=10, k=652 [B=3,916])."""
    import random as _random
    rng = _random.Random(20261231)
    checked = 0

    # 1. Exact Answer_j + E2E 2-server PIR + global Reconstruct kind-3 on (p=4, k=9 [B=58, H=30,856])
    p_s, k_s = 4, 9; B_s = 58; H_s = comb(B_s, 3)
    cq, iw, uw, oh_q, q2_q = build_query_6kp4(p_s, k_s)
    ca, xa, qa, outs_a = build_answer_6kp4(k_s)
    cr, oh_r, a1_r, a2_r, out_r = build_reconstruct(B_s)
    assert ca.size(outs_a) == GA_formula(k_s) and cr.size([out_r]) == GR_formula(k_s)

    db = [rng.randrange(2) for _ in range(H_s)]
    n_t = 32; mk = (1 << n_t) - 1
    t_idxs = [0, 1, 57, 58, H_s - 1] + [rng.randrange(H_s) for _ in range(n_t - 5)]
    t_u = [rng.getrandbits(B_s) for _ in range(n_t)]
    cols_q = {w: sum((1 << j) for j in range(n_t) if (t_idxs[j] >> bi) & 1) for bi, w in enumerate(iw)}
    for j, w in enumerate(uw): cols_q[w] = sum((1 << s_i) for s_i in range(n_t) if (t_u[s_i] >> j) & 1)
    val_q = _eval_all_sliced(cq, cols_q, n_t)
    cols_a1 = {xa[i]: (mk if db[i] else 0) for i in range(H_s)}
    cols_a2 = dict(cols_a1)
    for j in range(B_s):
        cols_a1[qa[j]] = cols_q[uw[j]]; cols_a2[qa[j]] = val_q[q2_q[j]]
    val_a1 = _eval_all_sliced(ca, cols_a1, n_t)
    val_a2 = _eval_all_sliced(ca, cols_a2, n_t)
    cols_r = {}
    for j in range(B_s):
        cols_r[oh_r[j]] = val_q[oh_q[j]]; cols_r[a1_r[j]] = val_a1[outs_a[j]]; cols_r[a2_r[j]] = val_a2[outs_a[j]]
    val_r = _eval_all_sliced(cr, cols_r, n_t)
    assert val_r[out_r] == sum((1 << j) for j in range(n_t) if db[t_idxs[j]])
    checked += n_t + ca.size(outs_a)

    # Honest-execution global ODC check on Reconstruct(B = 58) [173 gates]
    samples = []
    def add_honest(Q, u_m, mon):
        oh_v = (1 << Q[0]) | (1 << Q[1]) | (1 << Q[2]); q2_m = u_m ^ oh_v; a1_v = 0; a2_v = 0
        if mon is not None:
            e0, e1, e2 = mon
            for qm, tgt in ((u_m, 1), (q2_m, 2)):
                v0, v1, v2 = (qm >> e0) & 1, (qm >> e1) & 1, (qm >> e2) & 1
                rm = ((v1 & v2) << e0) | ((v0 & v2) << e1) | ((v0 & v1) << e2)
                if tgt == 1: a1_v = rm
                else: a2_v = rm
        samples.append((oh_v, a1_v, a2_v))
    for blk in range(B_s):
        b2 = (blk + 1) % B_s; b3 = (blk + 2) % B_s; b4 = (blk + 3) % B_s
        Q = (blk, b2, b3); oh_m = (1 << blk) | (1 << b2) | (1 << b3)
        add_honest(Q, 0, None); add_honest(Q, 0, Q); add_honest(Q, oh_m, Q)
        add_honest(Q, (1 << b2) | (1 << b3), Q)
        add_honest(Q, (1 << blk) | (1 << b2), (blk, b2, b4))
        add_honest(Q, (1 << b3), (blk, b2, b4))
    N_r = len(samples)
    cols_rg = {w: 0 for w in oh_r + a1_r + a2_r}
    for s_i, (oh_v, a1_v, a2_v) in enumerate(samples):
        bit = 1 << s_i
        for j in range(B_s):
            if (oh_v >> j) & 1: cols_rg[oh_r[j]] |= bit
            if (a1_v >> j) & 1: cols_rg[a1_r[j]] |= bit
            if (a2_v >> j) & 1: cols_rg[a2_r[j]] |= bit
    checked += _check_odc_domain(cr, [out_r], cols_rg, N_r, check_global=True)

    # 2. Headline production (p=10, k=652, B=3,916) sub-module zero-ODC audits (including exhaustive onehot(3916)!)
    p_h, k_h = 10, 652; B_h = 3916; hm1_h = 1957; q_h = 1305; H_h = comb(B_h, 3)
    N_s = 2048
    # divmod(3916) + divmod(1957)
    cd = Circuit(); iwd = [cd.input() for _ in range((H_h - 1).bit_length())]
    i1d, ab_d = build_divmod_const_clean(cd, [(w, 0) for w in iwd], B_h, H_h - 1)
    yb_d, xb_d = build_divmod_const_clean(cd, i1d, hm1_h, hm1_h * q_h - 1)
    outs_d = [w for w, _ in (ab_d + xb_d + yb_d) if w >= 0]
    idxs_d = [0, 1, H_h - 1, H_h - 2] + [rng.randrange(H_h) for _ in range(N_s - 4)]
    cols_d = {w: sum((1 << j) for j, iv in enumerate(idxs_d) if (iv >> bi) & 1) for bi, w in enumerate(iwd)}
    checked += _check_odc_domain(cd, outs_d, cols_d, N_s, check_global=False)

    # core_6kp4(10, 652) with corners + full boundary witnesses
    cc = Circuit(); xwc = [cc.input() for _ in range((hm1_h - 1).bit_length())]; ywc = [cc.input() for _ in range((q_h - 1).bit_length())]
    d1c, d12c = build_core_6kp4(cc, [(w, 0) for w in xwc], [(w, 0) for w in ywc], p_h, k_h)
    outs_c = [w for w, _ in (d1c + d12c) if w >= 0]
    pairs_c = [(0, 0), (hm1_h - 1, 0), (0, q_h - 1), (hm1_h - 1, q_h - 1),
               (hm1_h - 1, 1), (hm1_h - 2, 1), (hm1_h - 2, 2), (hm1_h - 1, 2)]
    for yv in range(q_h):
        yh = yv >> 1
        for dlt in (-1, 0, 1):
            xv = hm1_h - yh + dlt
            if 0 <= xv < hm1_h: pairs_c.append((xv, yv))
    while len(pairs_c) < 8192: pairs_c.append((rng.randrange(hm1_h), rng.randrange(q_h)))
    cols_c = {w: 0 for w in xwc + ywc}
    for j, (xv, yv) in enumerate(pairs_c):
        for bi, w in enumerate(xwc):
            if (xv >> bi) & 1: cols_c[w] |= (1 << j)
        for bi, w in enumerate(ywc):
            if (yv >> bi) & 1: cols_c[w] |= (1 << j)
    checked += _check_odc_domain(cc, outs_c, cols_c, len(pairs_c), check_global=False)

    # add_mod_B(d1) and add_mod_B(d12) at B = 3,916
    for max_d in (hm1_h, 4 * k_h + 2):
        cm = Circuit()
        aw_m = [cm.input() for _ in range((B_h - 1).bit_length())]
        dw_m = [cm.input() for _ in range(max_d.bit_length())]
        out_m = build_add_mod_B_clean(cm, [(w, 0) for w in aw_m], [(w, 0) for w in dw_m], B_h, max_d)
        outs_m = [w for w, _ in out_m if w >= 0]
        pairs_m = [(0, 1), (B_h - 1, max_d), (B_h - max_d, max_d), (B_h - 1, 1)] + [
            (rng.randrange(B_h), 1 + rng.randrange(max_d)) for _ in range(N_s - 4)]
        cols_m = {w: 0 for w in aw_m + dw_m}
        for j, (av, dv) in enumerate(pairs_m):
            for bi, w in enumerate(aw_m):
                if (av >> bi) & 1: cols_m[w] |= (1 << j)
            for bi, w in enumerate(dw_m):
                if (dv >> bi) & 1: cols_m[w] |= (1 << j)
        checked += _check_odc_domain(cm, outs_m, cols_m, N_s, check_global=False)

    # Exhaustive functional equality AND 0-ODC audit on production onehot(3916) over ALL 3,916 inputs!
    co = Circuit(); bwo = [co.input() for _ in range((B_h - 1).bit_length())]
    res_o = build_onehot_gen_clean(co, [(w, 0) for w in bwo], B_h, allow_neg_out=False)
    outs_o = [w for w, _ in res_o if w >= 0]
    cols_o = {w: sum((1 << x) for x in range(B_h) if (x >> bi) & 1) for bi, w in enumerate(bwo)}
    val_o = _eval_all_sliced(co, cols_o, B_h)
    for x_idx in range(B_h):
        assert val_o[outs_o[x_idx]] == (1 << x_idx)
    checked += _check_odc_domain(co, outs_o, cols_o, B_h, check_global=False) + B_h
    # Also verify exact additive decomposition GQ = GQ_unrank + B on headline production (p=10, k=652)
    cq_h, _, _, oh_h, q2_h = build_query_6kp4(p_h, k_h)
    assert cq_h.count_nots() == 0 and cq_h.size(oh_h + q2_h) == GQ_unrank_6kp4(p_h, k_h) + B_h == GQ_6kp4(p_h, k_h)
    return checked


def branch_coverage_report(exh_bc):
    par_bc = {}
    for p_e, k_p in PARAMS:
        build_unrank_6kp4(p_e, k_p, _branch_counts=par_bc)
    missing = sorted(set(par_bc) - set(exh_bc))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    return [{"branch": nm, "exhaustive_small_firings": exh_bc.get(nm, 0), "params_firings": par_bc.get(nm, 0)}
            for nm in sorted(set(exh_bc) | set(par_bc))]


# ----------------------------------------------------------------------------- Exact cost points & §9 native_points() interface
def point(p_exp, k_param):
    """Exact native-point record in rules.md §9 representation."""
    _check_param_range(p_exp, k_param)
    B = 6 * k_param + 4; n0 = comb(B, 3)
    R = (n0 + W - 1) // W
    GA = GA_formula(k_param)
    GQ_u = GQ_unrank_6kp4(p_exp, k_param)
    GQ = GQ_u + B
    GR = GR_formula(k_param)
    srv = {"S": n0, "R": R, "B": R, "U": n0, "GA": GA, "GP": 0, "Cq": B, "Ca": B}
    return {
        "id": f"k{k_param}_B{B}",
        "family": "woodruff-yekhanin-cyclic",
        "variant": "wy-k3-cyclic-6kp4",
        "params": {"p_exp": p_exp, "k": k_param, "B": B, "L_blk": 1, "w": W},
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
    return [point(p_e, k_p) for p_e, k_p in PARAMS]


def nominations():
    return [{"kind": "pad", "n": str(10 ** 10), "x": "k652_B3916"}]


def small_case_test():
    """Required rules.md §8.5/§9 small_case_test() export."""
    n_exh, exh_bc = verify_exhaustive_unrank()
    n_e2e = verify_e2e_pir_and_headline_odcs()
    bc = branch_coverage_report(exh_bc)
    return {
        "mode": "small_case_test",
        "passed": True,
        "scheme": "wy-k3-cyclic-6kp4",
        "branches_covered": True,
        "branch_count": len(bc),
        "exhaustive_unrank_all_valid_inputs": n_exh,
        "e2e_and_headline_odc_checks": n_e2e,
        "headline_gq_unrank": GQ_unrank_6kp4(10, 652),
        "headline_gq": GQ_6kp4(10, 652),
        "headline_gr": GR_formula(652),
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
