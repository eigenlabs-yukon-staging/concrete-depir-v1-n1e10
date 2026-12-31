"""Cost script: Woodruff-Yekhanin 3D-cube trilinear two-server PIR (wy-cube-3d, rules.md revision 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the closed-form cost theorem in
proof.md (§0, §5) and lists native points for n = 10^10. small_case_test() verifies:
  1. Exact gate counts (matching closed-form Dec_formula) and exhaustive functional correctness of
     build_onehot_lits / build_query across SMALL_CASES covering 100% of branches used in PARAMS
     (asserted via branch_coverage_report()).
  2. Exact global non-descendant existing-wire-replacement irredundancy (§5 kind 3) of Dec(m) across
     all SMALL_CASES axis sizes and the headline axes m in {2048, 2385}.
  3. Exact gate count of build_answer against GA_formula and build_reconstruct against GR_formula on small triples.
  4. End-to-end PIR protocol correctness (Query + Answer_1 + Answer_2 + Reconstruct) on small triples.

Parameters: integers e1 >= 2, e2 >= 2, m3 >= 4. Put m1 = 2^e1, m2 = 2^e2, M = m1 + m2 + m3, n0 = m1 * m2 * m3.
    per server (both identical):
      S = n0,  R = B = ceil(n0 / w),  U = n0,
      GA = 4*m1*m2*m3 + 3*m1*m2 + m2*m3 - m1 - m2 - m3,
      GP = 0,  Cq = M,  Ca = M
    client:
      GQ = Q(e1, e2, m3) = Dec(m1) + Dec(m2) + Dec(m3) + M
      GR = 3*M - 1
    errors: perfect correctness, perfect privacy.
"""

W = 32768
ZERO, ONE = -1, -2


class Circuit:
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
    def XOR(self, a, b): return self.gate(0b0110, a, b)

    def size(self, outputs):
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


# ----------------------------------------------------------------------------- range-aware 1-hot decoder (§4.2)
def _and_lit(c, a, b, _bc=None):
    """AND of two signed literals (wire, neg) -> signed literal (wire, 0), absorbing all negations."""
    wa, na = a
    wb, nb = b
    tbl = 0
    for x in (0, 1):
        for y in (0, 1):
            if (x ^ na) & (y ^ nb):
                tbl |= 1 << (2 * x + y)
    if _bc is not None:
        _bc[f"and_tbl_{tbl}"] = _bc.get(f"and_tbl_{tbl}", 0) + 1
    return (c.gate(tbl, wa, wb), 0)


def build_onehot_lits(c, bits, m, _bc=None):
    """Range-aware binary-to-one-hot decoder for x in [0, m), len(bits) = ceil(log2 m), m >= 2.

    Returns a list of m signed literals (wire, neg). For every m >= 4, every returned literal has neg == 0,
    zero standalone NOT gates are emitted, and no gate is replaceable by a constant or any non-descendant wire:
      - m == 2: [(bits[0], 1), (bits[0], 0)] (0 gates; negations absorbed by parent _and_lit)
      - m == 2^k (k >= 2): balanced split-half kL = floor(k/2), kR = ceil(k/2)
      - even m != 2^k: strip trailing 2^t factor (m = m_odd * 2^t, t >= 1) as exact Cartesian product
      - odd m >= 3 (2^(k-1) < m < 2^k, h = 2^(k-1), r = m - h): decode low = Dec(h) once on bits[:k-1];
        for j in [0, r), gate low[j] with NOT(msb); for j in [r, h), reuse low[j] directly; and for the
        upper r outputs output (msb, 0) directly when r == 1 or gate low[j] with msb when r >= 2.
    """
    assert m >= 2
    k = (m - 1).bit_length()
    assert len(bits) == k
    if m == 2:
        if _bc is not None:
            _bc["oh_m2"] = _bc.get("oh_m2", 0) + 1
        return [(bits[0], 1), (bits[0], 0)]
    if m == (1 << k):
        if _bc is not None:
            _bc["oh_pow2"] = _bc.get("oh_pow2", 0) + 1
        kL = k // 2
        kR = k - kL
        low = build_onehot_lits(c, bits[:kL], 1 << kL, _bc)
        high = build_onehot_lits(c, bits[kL:], 1 << kR, _bc)
        return [_and_lit(c, hi_l, lo_l, _bc) for hi_l in high for lo_l in low]
    t = (m & -m).bit_length() - 1
    if t >= 1:
        if _bc is not None:
            _bc["oh_even_strip"] = _bc.get("oh_even_strip", 0) + 1
        low = build_onehot_lits(c, bits[:t], 1 << t, _bc)
        high = build_onehot_lits(c, bits[t:], m >> t, _bc)
        return [_and_lit(c, hi_l, lo_l, _bc) for hi_l in high for lo_l in low]
    h = 1 << (k - 1)
    r = m - h
    b_msb = bits[k - 1]
    low = build_onehot_lits(c, bits[:k - 1], h, _bc)
    out_lo = [_and_lit(c, (b_msb, 1), low[j], _bc) for j in range(r)] + low[r:]
    if r == 1:
        if _bc is not None:
            _bc["oh_odd_r1"] = _bc.get("oh_odd_r1", 0) + 1
        out_hi = [(b_msb, 0)]
    else:
        if _bc is not None:
            _bc["oh_odd_rge2"] = _bc.get("oh_odd_rge2", 0) + 1
        out_hi = [_and_lit(c, (b_msb, 0), low[j], _bc) for j in range(r)]
    return out_lo + out_hi


def Dec_formula(m):
    """Exact closed-form gate count of build_onehot_lits for m >= 2 (proof.md §4.2)."""
    assert m >= 2
    if m == 2:
        return 0
    k = (m - 1).bit_length()
    if m == (1 << k):
        kL = k // 2
        kR = k - kL
        return Dec_formula(1 << kL) + Dec_formula(1 << kR) + m
    t = (m & -m).bit_length() - 1
    if t >= 1:
        return Dec_formula(1 << t) + Dec_formula(m >> t) + m
    h = 1 << (k - 1)
    r = m - h
    return Dec_formula(h) + (1 if r == 1 else 2 * r)


_DEC = {}


def Dec(m):
    """Exact gate count of build_onehot_lits for x in [0, m), m >= 4 (asserted equal to Dec_formula(m))."""
    if m not in _DEC:
        c = Circuit()
        k = (m - 1).bit_length()
        bits = [c.input() for _ in range(k)]
        lits = build_onehot_lits(c, bits, m)
        assert all(neg == 0 for _, neg in lits)
        sz = c.size([w for w, _ in lits])
        assert sz == Dec_formula(m), ("Dec_formula_mismatch", m, sz, Dec_formula(m))
        _DEC[m] = sz
    return _DEC[m]


def build_query(e1, e2, m3, _bc=None):
    """Query circuit of proof.md §4.2 for e1 >= 2, e2 >= 2, m3 >= 4.

    Inputs:
      idx_w:  l = e1 + e2 + ceil(log2 m3) wires holding i in [0, 2^(e1+e2)*m3), LSB first
      coins:  M = 2^e1 + 2^e2 + m3 uniform coins (u, v, y)
    Outputs:
      oh_w:   M wires holding (e_{a*}, e_{b*}, e_{c*}) (kept as client state)
      q2_w:   M wires holding q_2 = coins XOR oh_w (sent to server 2; q_1 = coins is free wiring)
    """
    assert e1 >= 2 and e2 >= 2 and m3 >= 4
    m1, m2 = 1 << e1, 1 << e2
    M = m1 + m2 + m3
    k3 = (m3 - 1).bit_length()
    c = Circuit()
    idx_w = [c.input() for _ in range(e1 + e2 + k3)]
    coins = [c.input() for _ in range(M)]
    a_w = idx_w[:e1]
    b_w = idx_w[e1:e1 + e2]
    c_w = idx_w[e1 + e2:]
    lits = (
        build_onehot_lits(c, a_w, m1, _bc)
        + build_onehot_lits(c, b_w, m2, _bc)
        + build_onehot_lits(c, c_w, m3, _bc)
    )
    assert all(neg == 0 for _, neg in lits)
    oh_w = [w for w, _ in lits]
    q2_w = [c.XOR(cj, ej) for cj, ej in zip(coins, oh_w)]
    return c, idx_w, coins, oh_w, q2_w


def Q(e1, e2, m3):
    """Exact GQ: Dec(2^e1) + Dec(2^e2) + Dec(m3) + (2^e1 + 2^e2 + m3)."""
    m1, m2 = 1 << e1, 1 << e2
    return Dec(m1) + Dec(m2) + Dec(m3) + (m1 + m2 + m3)


# ----------------------------------------------------------------------------- Answer & Reconstruct circuits (§4.3, §4.4)
def GA_formula(m1, m2, m3):
    """Exact closed-form gate count of factored Answer_j (§4.3)."""
    return 4 * m1 * m2 * m3 + 3 * m1 * m2 + m2 * m3 - m1 - m2 - m3


def GR_formula(m1, m2, m3):
    """Exact closed-form gate count of XOR-first one-hot Reconstruct (§4.4)."""
    return 3 * (m1 + m2 + m3) - 1


def build_answer(c, x_wires, u_w, v_w, y_w, m1, m2, m3):
    """Factored trilinear partial-derivative circuit Answer_j of proof.md §4.3.
    x_wires[a + m1 * (b + m2 * cv)] is bit x[a, b, cv].
    Returns (A_w, B_w, C_w) of lengths (m1, m2, m3).
    """
    def xat(a, b, cv):
        return x_wires[a + m1 * (b + m2 * cv)]

    P = [[None] * m2 for _ in range(m1)]
    for a in range(m1):
        for b in range(m2):
            acc = c.AND(xat(a, b, 0), y_w[0])
            for cv in range(1, m3):
                acc = c.XOR(acc, c.AND(xat(a, b, cv), y_w[cv]))
            P[a][b] = acc

    A_w = []
    for a in range(m1):
        acc = c.AND(P[a][0], v_w[0])
        for b in range(1, m2):
            acc = c.XOR(acc, c.AND(P[a][b], v_w[b]))
        A_w.append(acc)

    B_w = []
    for b in range(m2):
        acc = c.AND(P[0][b], u_w[0])
        for a in range(1, m1):
            acc = c.XOR(acc, c.AND(P[a][b], u_w[a]))
        B_w.append(acc)

    Q_tbl = [[None] * m3 for _ in range(m2)]
    for b in range(m2):
        for cv in range(m3):
            acc = c.AND(xat(0, b, cv), u_w[0])
            for a in range(1, m1):
                acc = c.XOR(acc, c.AND(xat(a, b, cv), u_w[a]))
            Q_tbl[b][cv] = acc

    C_w = []
    for cv in range(m3):
        acc = c.AND(Q_tbl[0][cv], v_w[0])
        for b in range(1, m2):
            acc = c.XOR(acc, c.AND(Q_tbl[b][cv], v_w[b]))
        C_w.append(acc)

    return A_w, B_w, C_w


def build_reconstruct(c, oh_w, a1_w, a2_w):
    """XOR-first one-hot reconstruction circuit of proof.md §4.4: XOR_t (oh[t] & (a1[t] ^ a2[t]))."""
    M = len(oh_w)
    acc = c.AND(oh_w[0], c.XOR(a1_w[0], a2_w[0]))
    for t in range(1, M):
        acc = c.XOR(acc, c.AND(oh_w[t], c.XOR(a1_w[t], a2_w[t])))
    return acc


# ----------------------------------------------------------------------------- small-case & branch coverage tests (§8.5)
SMALL_CASES = [
    (2, 2, 4),   # pow2
    (2, 2, 5),   # odd r=1
    (2, 2, 6),   # even strip 2*3 (hits oh_even_strip, oh_m2, oh_odd_r1)
    (2, 2, 7),   # odd r=3 (hits oh_odd_rge2)
    (2, 3, 9),   # odd k=4, r=1 + pow2 k=3
    (2, 3, 10),  # even strip 2*5
    (2, 3, 12),  # even strip 4*3
    (3, 3, 13),  # odd k=4, r=5
    (3, 3, 15),  # odd k=4, r=7
]

# Native points declared for n = 10^10 bits (and neighboring balanced shapes).
PARAMS = [
    (11, 11, 2385),  # headline: n0 = 10,003,415,040 (S = 1.00034 n, C = 12,962, L = 33,149)
    (10, 11, 4769),  # n0 = 10,001,317,888 (S = 1.00013 n)
    (10, 10, 9537),  # n0 = 10,000,269,312 (S = 1.00003 n)
    (11, 11, 2400),  # n0 = 10,066,329,600 (even strip 32*75)
    (11, 11, 2560),  # n0 = 10,737,418,240 (even strip 512*5)
    (11, 11, 4096),  # n0 = 17,179,869,184 (all pow2)
]


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    """Verify every construction branch of build_query used in target_params is fired in exhaustive cases."""
    if target_params is None:
        target_params = PARAMS
    per_exh, per_cases = {}, {}
    for e1, e2, m3 in cases:
        bc = {}
        build_query(e1, e2, m3, _bc=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((e1, e2, m3), cnt))
    per_par = {}
    for e1, e2, m3 in target_params:
        bc = {}
        build_query(e1, e2, m3, _bc=bc)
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
        if nd[0] == "g":
            val[i] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[i] = (~val[nd[1]]) & mask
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


def verify_dec_no_wire_replacement(m):
    """Exact §5 kind 3 check on build_onehot_lits(m) over all x in [0, m):
    asserts zero gates can be replaced by constant 0, constant 1, or ANY non-descendant wire."""
    c = Circuit()
    k = (m - 1).bit_length()
    bits = [c.input() for _ in range(k)]
    lits = build_onehot_lits(c, bits, m)
    assert all(neg == 0 for _, neg in lits)
    outs = [w for w, _ in lits]
    full_mask = (1 << m) - 1
    n_nodes = len(c.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i); desc[u].update(desc[i])
        elif nd[0] == "not":
            desc[nd[1]].add(i); desc[nd[1]].update(desc[i])
    reach = set()
    st = list(outs)
    while st:
        v = st.pop()
        if v in reach: continue
        reach.add(v)
        nd = c.nodes[v]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                if u >= 0: st.append(u)
        elif nd[0] == "not":
            if nd[1] >= 0: st.append(nd[1])
    gates = sorted(i for i in reach if c.nodes[i][0] != "in")
    assert len(gates) == Dec_formula(m)
    assert all(c.nodes[g][0] == "g" for g in gates), ("standalone_not", m)
    base = {ZERO: 0, ONE: full_mask}
    for bi, w in enumerate(bits):
        col = 0
        for x in range(m):
            if (x >> bi) & 1:
                col |= 1 << x
        base[w] = col
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], full_mask)
        elif nd[0] == "not":
            base[i] = (~base[nd[1]]) & full_mask
    for j, o in enumerate(outs):
        assert base[o] == (1 << j), ("dec_wrong", m, j)
    all_wires = sorted(reach)
    for g in gates:
        d_sorted = sorted(desc[g] & reach)
        v2 = dict(base)
        v2[g] = (~base[g]) & full_mask
        for i in d_sorted:
            nd = c.nodes[i]
            if nd[0] == "g":
                v2[i] = _slice(nd[1], v2[nd[2]], v2[nd[3]], full_mask)
            elif nd[0] == "not":
                v2[i] = (~v2[nd[1]]) & full_mask
        obs = 0
        for o in outs:
            if o == g or o in desc[g]:
                obs |= base[o] ^ v2[o]
        vg = base[g]
        assert (vg & obs) != 0, ("const0_replaceable", m, g)
        assert ((vg ^ full_mask) & obs) != 0, ("const1_replaceable", m, g)
        for w in all_wires:
            if w != g and w not in desc[g]:
                assert ((base[w] ^ vg) & obs) != 0, ("wire_replaceable", m, g, w)
    return len(gates)


def small_case_test(cases=SMALL_CASES):
    """Exhaustively verify Query, Answer, Reconstruct, branch coverage, §5 kind-3 wire irredundancy, and E2E PIR."""
    if cases is SMALL_CASES:
        branch_coverage_report(cases, PARAMS)
    checked = 0

    # 1a. Exhaustive verification of build_query on EVERY valid index i in [0, n0) AND EVERY coin mask z in {0,1}^M
    #     for the four smallest cases covering all construction branches: (2,2,4), (2,2,5), (2,2,6), (2,2,7).
    for e1, e2, m3 in [(2, 2, 4), (2, 2, 5), (2, 2, 6), (2, 2, 7)]:
        m1, m2 = 1 << e1, 1 << e2
        M = m1 + m2 + m3
        n0 = m1 * m2 * m3
        c, idx_w, coins, oh_w, q2_w = build_query(e1, e2, m3)
        assert c.size(oh_w + q2_w) == Q(e1, e2, m3)
        block = 1 << M
        ones_blk = (1 << block) - 1
        z_cols = [int("".join("1" if (zv >> t) & 1 else "0" for zv in range(block - 1, -1, -1)), 2) for t in range(M)]
        z_flip = [ones_blk ^ zc for zc in z_cols]
        chunk = max(1, min(n0, (1 << 17) // block))
        for off in range(0, n0, chunk):
            end = min(n0, off + chunk)
            cnt = end - off
            cols = []
            for bi in range(len(idx_w)):
                col = 0
                for iv in range(end - 1, off - 1, -1):
                    col = (col << block) | (ones_blk if ((iv >> bi) & 1) else 0)
                cols.append(col)
            for t in range(M):
                cols.append(_rep_bits(z_cols[t], block, cnt))
            outs = _eval_sliced(c, cols, oh_w + q2_w, cnt * block)
            for t in range(M):
                want_oh, want_q2 = 0, 0
                for iv in range(end - 1, off - 1, -1):
                    a = iv & (m1 - 1)
                    b = (iv >> e1) & (m2 - 1)
                    cv = iv >> (e1 + e2)
                    in_pos = (t == a) or (t == m1 + b) or (t == m1 + m2 + cv)
                    want_oh = (want_oh << block) | (ones_blk if in_pos else 0)
                    want_q2 = (want_q2 << block) | (z_flip[t] if in_pos else z_cols[t])
                assert outs[t] == want_oh, ("exh_oh", e1, e2, m3, t, off)
                assert outs[M + t] == want_q2, ("exh_q2", e1, e2, m3, t, off)
                checked += 2 * cnt * block

    # 1b. Exhaustive verification of build_query on EVERY valid index i in [0, n0) across all remaining SMALL_CASES
    for e1, e2, m3 in cases:
        m1, m2 = 1 << e1, 1 << e2
        M = m1 + m2 + m3
        n0 = m1 * m2 * m3
        c, idx_w, coins, oh_w, q2_w = build_query(e1, e2, m3)
        assert c.size(oh_w + q2_w) == Q(e1, e2, m3), ("GQ_mismatch", e1, e2, m3)
        n_vecs = 2 * n0
        cols = []
        for b in range(len(idx_w)):
            col = 0
            for i_val in range(n0):
                if (i_val >> b) & 1:
                    col |= (1 << (2 * i_val)) | (1 << (2 * i_val + 1))
            cols.append(col)
        coin_alt = 0
        for i_val in range(n0):
            coin_alt |= 1 << (2 * i_val + 1)
        for _ in range(M):
            cols.append(coin_alt)
        outs = _eval_sliced(c, cols, oh_w + q2_w, n_vecs)
        for i_val in range(n0):
            a = i_val & (m1 - 1)
            b = (i_val >> e1) & (m2 - 1)
            cv = i_val >> (e1 + e2)
            want_pos = {a, m1 + b, m1 + m2 + cv}
            for t in range(M):
                wbit = 1 if t in want_pos else 0
                got_oh0 = (outs[t] >> (2 * i_val)) & 1
                got_oh1 = (outs[t] >> (2 * i_val + 1)) & 1
                got_q0 = (outs[M + t] >> (2 * i_val)) & 1
                got_q1 = (outs[M + t] >> (2 * i_val + 1)) & 1
                assert got_oh0 == wbit and got_oh1 == wbit, ("oh", e1, e2, m3, i_val, t)
                assert got_q0 == wbit and got_q1 == (wbit ^ 1), ("q2", e1, e2, m3, i_val, t)
                checked += 4

    # 1c. Exact global non-descendant existing-wire-replacement check (§5 kind 3) on all small axes + headline axes
    for m_chk in [4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 2048, 2385]:
        checked += verify_dec_no_wire_replacement(m_chk)

    # 2. Exact gate count & end-to-end protocol verification of Answer_j and Reconstruct on small triples
    h = 0x9E3779B97F4A7C15
    for e1, e2, m3 in [(2, 2, 4), (2, 2, 5), (2, 2, 6), (2, 3, 5)]:
        m1, m2 = 1 << e1, 1 << e2
        M = m1 + m2 + m3
        n0 = m1 * m2 * m3
        ca = Circuit()
        xw = [ca.input() for _ in range(n0)]
        uw = [ca.input() for _ in range(m1)]
        vw = [ca.input() for _ in range(m2)]
        yw = [ca.input() for _ in range(m3)]
        Aw, Bw, Cw = build_answer(ca, xw, uw, vw, yw, m1, m2, m3)
        ans_outs = Aw + Bw + Cw
        assert ca.size(ans_outs) == GA_formula(m1, m2, m3), ("GA", m1, m2, m3)

        cr = Circuit()
        oh_in = [cr.input() for _ in range(M)]
        a1_in = [cr.input() for _ in range(M)]
        a2_in = [cr.input() for _ in range(M)]
        rec_out = build_reconstruct(cr, oh_in, a1_in, a2_in)
        assert cr.size([rec_out]) == GR_formula(m1, m2, m3), ("GR", m1, m2, m3)

        cq, idx_w, coins, oh_w, q2_w = build_query(e1, e2, m3)

        db = []
        for _ in range(n0):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            db.append((h >> 63) & 1)

        for i_val in range(n0):
            c_bits = []
            for _ in range(M):
                h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                c_bits.append((h >> 63) & 1)
            i_bits = [(i_val >> bt) & 1 for bt in range(len(idx_w))]
            q_res = cq.evaluate(i_bits + c_bits, oh_w + q2_w)
            oh_val = q_res[:M]
            q1_val = c_bits
            q2_val = q_res[M:]
            a1_val = ca.evaluate(db + q1_val, ans_outs)
            a2_val = ca.evaluate(db + q2_val, ans_outs)
            got_bit = cr.evaluate(oh_val + a1_val + a2_val, [rec_out])[0]
            assert got_bit == db[i_val], ("e2e", e1, e2, m3, i_val)
            checked += 1

    # 3. Verify Query exact gate count and sampled functional correctness on every listed PARAMS entry
    for e1, e2, m3 in PARAMS:
        m1, m2 = 1 << e1, 1 << e2
        M = m1 + m2 + m3
        n0 = m1 * m2 * m3
        c, idx_w, coins, oh_w, q2_w = build_query(e1, e2, m3)
        assert c.size(oh_w + q2_w) == Q(e1, e2, m3)
        test_idx = [0, 1, m1 - 1, m1, m1 * m2 - 1, m1 * m2, n0 - 2, n0 - 1]
        for _ in range(24):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            test_idx.append(h % n0)
        for i_val in test_idx:
            i_bits = [(i_val >> bt) & 1 for bt in range(len(idx_w))]
            c_bits = [(i_val + t) & 1 for t in range(M)]
            res = c.evaluate(i_bits + c_bits, oh_w + q2_w)
            a = i_val & (m1 - 1)
            b = (i_val >> e1) & (m2 - 1)
            cv = i_val >> (e1 + e2)
            want_pos = {a, m1 + b, m1 + m2 + cv}
            for t in range(M):
                wb = 1 if t in want_pos else 0
                assert res[t] == wb and res[M + t] == (wb ^ c_bits[t])
            checked += 2 * M

    return checked


# ----------------------------------------------------------------------------- the cost theorem (§5)
def point(e1, e2, m3, w=W):
    if e1 < 2 or e2 < 2 or m3 < 4:
        raise ValueError("needs e1 >= 2, e2 >= 2, m3 >= 4")
    m1, m2 = 1 << e1, 1 << e2
    M = m1 + m2 + m3
    n0 = m1 * m2 * m3
    R = (n0 + w - 1) // w
    server = dict(
        S=n0,
        R=R,
        B=R,
        U=n0,
        GA=GA_formula(m1, m2, m3),
        GP=0,
        Cq=M,
        Ca=M,
    )
    return dict(
        family="woodruff-yekhanin",
        variant="wy-cube-3d",
        params=dict(e1=e1, e2=e2, m3=m3),
        source_stated=True,
        n0=n0,
        servers=[dict(server), dict(server)],
        GQ=Q(e1, e2, m3),
        GR=GR_formula(m1, m2, m3),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(e1, e2, m3, w) for e1, e2, m3 in PARAMS]


def nominations():
    return []


# --- Yukon llm-verifier Docker initial_runs entrypoint (stdin JSON -> stdout JSON) ---
def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            Wv = W * s["R"] + s["GA"]
            print(p["params"], "n0=%d" % p["n0"], "W=%d" % Wv, "S=%d" % s["S"],
                  "C=%d" % (s["Cq"] + s["Ca"]), "L=%d" % (p["GQ"] + p["GR"]),
                  "P=%d" % (s["S"] + s["GP"]))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        rows = branch_coverage_report()
        out = {
            "mode": "small_case_test",
            "passed": True,
            "checked": checked,
            "branches_covered": all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0),
            "branch_coverage": rows,
        }
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            pr = p["params"]
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"e{pr['e1']}e{pr['e2']}m{pr['m3']}",
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
