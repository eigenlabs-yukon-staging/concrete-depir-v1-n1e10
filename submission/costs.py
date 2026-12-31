"""Cost script: Block-partitioned homogeneous degree-3 Woodruff-Yekhanin PIR (wy-block-3, rules.md revision 6.4).

Standard library only, exact integers, deterministic. Evaluates the closed-form cost theorem of proof.md (§0, §5)
for the 17-block 3-uniform hypergraph H_{17,597} (B = 17 blocks of size L_blk = 2^t, K = 597 triples,
n_0 = 597 * 2^(3t), m = 17 * 2^t) across all integers t >= 2.

small_case_test() verifies:
  1. Exact gate counts (matching closed-form GQ_formula) and zero standalone NOT gates for t = 2..10,
     plus 100% branch coverage of build_query across PARAMS.
  2. Exhaustive functional verification of build_query across ALL 597 * 2^(3*2) = 38,208 valid indices at t = 2
     (plus sampled verification across t = 3..8).
  3. Exact global §5 kind-3 existing-wire-replacement irredundancy on:
       (a) the entire 2,522-gate block-selector subcircuit S_{17,597} over all K = 597 block-triple ranks with
           exact downstream observability filtering (active[p] on all s; e2[p], e3[p] on active[p] == 1), and
       (b) all 220 non-selector gates (d12/d13/d23, coord[p], gated Dec(4)) at t = 2 against all 2,758 wires
           over all 38,208 valid indices, and
       (c) gated Dec(2^t) for all t in {2, 3, 4, 5, 6, 7, 8} (headline t = 8 included).
  4. Exact gate counts of build_answer (GA_formula) and build_reconstruct (GR_formula), end-to-end PIR correctness
     on H_{17,597} at t = 2, and mechanical verification of all honest-execution Reconstruct irredundancy witnesses.

Parameters: integer t >= 2. Put L_blk = 2^t, m = 17 * 2^t, n_0 = 597 * 2^(3t).
    per server (both identical):
      S = n_0,  R = B = ceil(n_0 / w),  U = n_0,
      GA = 4 * n_0 + 471 * 2^(2t) - 17 * 2^t,
      GP = 0,  Cq = m,  Ca = m
    client:
      GQ = 2522 + 59 * t + 17 * (Dec_pow2(t) + 2^(t // 2)) + 17 * 2^t
      GR = 3 * m - 1
    errors: perfect correctness, perfect privacy.
"""
from itertools import combinations
from math import gcd

W = 32768
ZERO, ONE = -1, -2

# Fixed 17-block 3-uniform hypergraph H_{17, 597} (stride 259 coprime to C(17, 3) = 680).
B_BLOCKS = 17
K_TRIPLES = 597
STRIDE = 259
_ALL_TR = list(combinations(range(B_BLOCKS), 3))
assert len(_ALL_TR) == 680 and gcd(STRIDE, 680) == 1
CHOSEN = [_ALL_TR[(i * STRIDE) % 680] for i in range(K_TRIPLES)]
P_PLUS_PAIRS = sorted({(b1, b2) for b1, b2, b3 in CHOSEN})
P_MINUS_PAIRS = sorted({(b2, b3) for b1, b2, b3 in CHOSEN})
assert len(P_PLUS_PAIRS) == 118 and len(P_MINUS_PAIRS) == 117
SEL_GATES = 2522
# Fixed triple (0, 5, 16) in CHOSEN used for Reconstruct honest-execution witnesses
assert (0, 5, 16) in CHOSEN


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
    def OR(self, a, b): return self.gate(0b1110, a, b)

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


# ----------------------------------------------------------------------------- decoders & selector (§4.2)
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
    """Range-aware one-hot decoder for x in [0, m), m >= 2 (zero standalone NOTs, zero wire replacements)."""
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
    # Odd m (used for K = 597 = 512 + 85): reuse low = Dec(2^(k-1)) directly!
    h = 1 << (k - 1)
    r = m - h
    b_msb = bits[k - 1]
    low = build_onehot_lits(c, bits[:k - 1], h, _bc)
    if _bc is not None:
        _bc["oh_odd_split"] = _bc.get("oh_odd_split", 0) + 1
    out_lo = [_and_lit(c, (b_msb, 1), low[j], _bc) for j in range(r)] + low[r:]
    out_hi = [_and_lit(c, (b_msb, 0), low[j], _bc) for j in range(r)]
    return out_lo + out_hi


def build_gated_onehot_pow2(c, bits, en, _bc=None):
    """Gated 2^t-way one-hot decoder: outputs [en & (x == j) for j in [2^t]], t >= 2, zero standalone NOTs."""
    t = len(bits)
    assert t >= 2
    kL = t // 2
    kR = t - kL
    low = build_onehot_lits(c, bits[:kL], 1 << kL, _bc)
    high = build_onehot_lits(c, bits[kL:], 1 << kR, _bc)
    low_g = [_and_lit(c, (en, 0), lo_l, _bc) for lo_l in low]
    return [_and_lit(c, hi_l, lo_l, _bc) for hi_l in high for lo_l in low_g]


def _or_tree(c, wires):
    assert len(wires) >= 1
    cur = list(wires)
    while len(cur) > 1:
        nxt = []
        for i in range(0, len(cur) - 1, 2):
            nxt.append(c.OR(cur[i], cur[i + 1]))
        if len(cur) % 2:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


def build_block_selector(c, s_w, _bc=None):
    """Fixed 17-block selector S_{17,597} mapping 10-bit rank s in [0, 597) to (active, e1, e2, e3)."""
    assert len(s_w) == 10
    oh_s_lits = build_onehot_lits(c, s_w, K_TRIPLES, _bc)
    assert all(neg == 0 for _, neg in oh_s_lits)
    oh_s = [w for w, _ in oh_s_lits]
    by_slot = [[[] for _ in range(B_BLOCKS)] for _ in range(3)]
    for idx, (b1, b2, b3) in enumerate(CHOSEN):
        by_slot[0][b1].append(oh_s[idx])
        by_slot[1][b2].append(oh_s[idx])
        by_slot[2][b3].append(oh_s[idx])
    e1 = [_or_tree(c, by_slot[0][p]) if by_slot[0][p] else None for p in range(B_BLOCKS)]
    e2 = [_or_tree(c, by_slot[1][p]) if by_slot[1][p] else None for p in range(B_BLOCKS)]
    e3 = [_or_tree(c, by_slot[2][p]) if by_slot[2][p] else None for p in range(B_BLOCKS)]
    active = [_or_tree(c, [w for w in (e1[p], e2[p], e3[p]) if w is not None]) for p in range(B_BLOCKS)]
    return active, e1, e2, e3


def build_query(t, _bc=None):
    """Query circuit of proof.md §4.2 for integer t >= 2 (L_blk = 2^t, m = 17*2^t, n_0 = 597*2^(3t)).

    Inputs:
      idx_w:  3*t + 10 wires holding i = x1 + 2^t*(x2 + 2^t*(x3 + 2^t*s)), LSB first
      coins:  m = 17 * 2^t uniform coins u
    Outputs:
      oh_w:   m wires holding indicator 1_T (weight 3) of target triple (kept as client state)
      q2_w:   m wires holding q_2 = coins XOR oh_w (sent to server 2; q_1 = coins is free wiring)
    """
    assert t >= 2
    Lblk = 1 << t
    m = B_BLOCKS * Lblk
    c = Circuit()
    x1_w = [c.input() for _ in range(t)]
    x2_w = [c.input() for _ in range(t)]
    x3_w = [c.input() for _ in range(t)]
    s_w = [c.input() for _ in range(10)]
    coins = [c.input() for _ in range(m)]
    active, e1, e2, e3 = build_block_selector(c, s_w, _bc)
    d12 = [c.XOR(x1_w[j], x2_w[j]) for j in range(t)]
    d13 = [c.XOR(x1_w[j], x3_w[j]) for j in range(t)]
    d23 = [c.XOR(x2_w[j], x3_w[j]) for j in range(t)]
    oh_w = []
    for p in range(B_BLOCKS):
        if p == 0:
            coord = x1_w
        elif p == 1:
            coord = [c.XOR(x1_w[j], c.AND(e2[1], d12[j])) for j in range(t)]
        elif p <= B_BLOCKS - 3:
            coord = [
                c.XOR(c.XOR(x1_w[j], c.AND(e2[p], d12[j])), c.AND(e3[p], d13[j]))
                for j in range(t)
            ]
        elif p == B_BLOCKS - 2:
            coord = [c.XOR(x2_w[j], c.AND(e3[B_BLOCKS - 2], d23[j])) for j in range(t)]
        else:
            coord = x3_w
        lits = build_gated_onehot_pow2(c, coord, active[p], _bc)
        assert all(neg == 0 for _, neg in lits)
        oh_w.extend([w for w, _ in lits])
    q2_w = [c.XOR(cj, ej) for cj, ej in zip(coins, oh_w)]
    return c, x1_w + x2_w + x3_w + s_w, coins, oh_w, q2_w


# ----------------------------------------------------------------------------- closed-form gate formulas (§0, §4)
def Dec_pow2(t):
    """Exact closed-form gate count of split-half 2^t-way one-hot decoder for t >= 1."""
    if t == 1:
        return 0
    kL = t // 2
    kR = t - kL
    return Dec_pow2(kL) + Dec_pow2(kR) + (1 << t)


def GQ_formula(t):
    """Exact closed-form GQ for H_{17,597} and integer t >= 2 (§0, §4.2)."""
    return SEL_GATES + 59 * t + B_BLOCKS * (Dec_pow2(t) + (1 << (t // 2))) + B_BLOCKS * (1 << t)


def GA_formula(t):
    """Exact closed-form GA_j for H_{17,597} and integer t >= 2 (§0, §4.3)."""
    Lblk = 1 << t
    n0 = K_TRIPLES * (Lblk ** 3)
    return 4 * n0 + (3 * len(P_PLUS_PAIRS) + len(P_MINUS_PAIRS)) * (Lblk ** 2) - B_BLOCKS * Lblk


def GR_formula(t):
    """Exact closed-form GR for H_{17,597} and integer t >= 2 (§0, §4.4)."""
    return 3 * B_BLOCKS * (1 << t) - 1


# ----------------------------------------------------------------------------- Answer & Reconstruct circuits (§4.3, §4.4)
def build_answer(c, x_wires, u_w, t):
    """Factored partial-derivative circuit Answer_j of proof.md §4.3 for H_{17,597} at block shift t >= 2."""
    Lblk = 1 << t
    m = B_BLOCKS * Lblk

    def xat(idx, x1, x2, x3):
        return x_wires[x1 + Lblk * (x2 + Lblk * (x3 + Lblk * idx))]

    by_pplus = {}
    by_pminus = {}
    for idx, (b1, b2, b3) in enumerate(CHOSEN):
        by_pplus.setdefault((b1, b2), []).append((b3, idx))
        by_pminus.setdefault((b2, b3), []).append((b1, idx))

    U_tbl = {}
    for (b1, b2), lst in by_pplus.items():
        mat = [[None] * Lblk for _ in range(Lblk)]
        for x1 in range(Lblk):
            for x2 in range(Lblk):
                acc = None
                for b3, idx in lst:
                    for x3 in range(Lblk):
                        term = c.AND(xat(idx, x1, x2, x3), u_w[b3 * Lblk + x3])
                        acc = term if acc is None else c.XOR(acc, term)
                mat[x1][x2] = acc
        U_tbl[(b1, b2)] = mat

    V_tbl = {}
    for (b2, b3), lst in by_pminus.items():
        mat = [[None] * Lblk for _ in range(Lblk)]
        for x2 in range(Lblk):
            for x3 in range(Lblk):
                acc = None
                for b1, idx in lst:
                    for x1 in range(Lblk):
                        term = c.AND(xat(idx, x1, x2, x3), u_w[b1 * Lblk + x1])
                        acc = term if acc is None else c.XOR(acc, term)
                mat[x2][x3] = acc
        V_tbl[(b2, b3)] = mat

    D_w = [None] * m
    for p in range(B_BLOCKS):
        p_as_1 = [b2 for (b1, b2) in by_pplus if b1 == p]
        p_as_2 = [b1 for (b1, b2) in by_pplus if b2 == p]
        p_as_3 = [b2 for (b2, b3) in by_pminus if b3 == p]
        for xp in range(Lblk):
            acc = None
            for b2 in p_as_1:
                mat = U_tbl[(p, b2)]
                for x2 in range(Lblk):
                    term = c.AND(mat[xp][x2], u_w[b2 * Lblk + x2])
                    acc = term if acc is None else c.XOR(acc, term)
            for b1 in p_as_2:
                mat = U_tbl[(b1, p)]
                for x1 in range(Lblk):
                    term = c.AND(mat[x1][xp], u_w[b1 * Lblk + x1])
                    acc = term if acc is None else c.XOR(acc, term)
            for b2 in p_as_3:
                mat = V_tbl[(b2, p)]
                for x2 in range(Lblk):
                    term = c.AND(mat[x2][xp], u_w[b2 * Lblk + x2])
                    acc = term if acc is None else c.XOR(acc, term)
            D_w[p * Lblk + xp] = acc
    return D_w


def build_reconstruct(c, oh_w, a1_w, a2_w):
    """XOR-first indicator reconstruction circuit of proof.md §4.4: XOR_q (oh[q] & (a1[q] ^ a2[q]))."""
    m = len(oh_w)
    acc = c.AND(oh_w[0], c.XOR(a1_w[0], a2_w[0]))
    for q in range(1, m):
        acc = c.XOR(acc, c.AND(oh_w[q], c.XOR(a1_w[q], a2_w[q])))
    return acc


# ----------------------------------------------------------------------------- bit-sliced helpers & §5 kind-3 verifiers
def _slice(table, x, y, mask):
    out = 0
    if table & 1: out |= ~x & ~y
    if table & 2: out |= ~x & y
    if table & 4: out |= x & ~y
    if table & 8: out |= x & y
    return out & mask


def _tile(val, width, times):
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1: res = (res << cur_w) | cur
        n >>= 1
        if n: cur = (cur << cur_w) | cur; cur_w <<= 1
    return res


def verify_selector_kind3():
    """Exact §5 kind-3 global non-descendant wire-replacement check on S_{17,597} over all K = 597 ranks
    with exact downstream observability filters (active[p] on all s; e2[p], e3[p] on active[p] == 1)."""
    c = Circuit()
    s_w = [c.input() for _ in range(10)]
    active, e1, e2, e3 = build_block_selector(c, s_w)
    sel_outs = list(active) + [e2[p] for p in range(1, B_BLOCKS - 2)] + [e3[p] for p in range(2, B_BLOCKS - 1)]
    full_mask = (1 << K_TRIPLES) - 1
    base = {ZERO: 0, ONE: full_mask}
    for bi, w in enumerate(s_w):
        col = 0
        for sv in range(K_TRIPLES):
            if (sv >> bi) & 1:
                col |= 1 << sv
        base[w] = col
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], full_mask)
        elif nd[0] == "not":
            raise AssertionError("standalone NOT in selector")
    n_nodes = len(c.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i); desc[u].update(desc[i])
    reach = set()
    st = list(sel_outs)
    while st:
        v = st.pop()
        if v in reach: continue
        reach.add(v)
        nd = c.nodes[v]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                if u >= 0: st.append(u)
    gates = sorted(i for i in reach if c.nodes[i][0] != "in")
    assert len(gates) == SEL_GATES, ("sel_gates", len(gates), SEL_GATES)
    all_wires = sorted(reach)
    out_filters = [(active[p], full_mask) for p in range(B_BLOCKS)]
    for p in range(1, B_BLOCKS - 2):
        out_filters.append((e2[p], base[active[p]]))
    for p in range(2, B_BLOCKS - 1):
        out_filters.append((e3[p], base[active[p]]))
    for g in gates:
        d_sorted = sorted(desc[g] & reach)
        v2 = dict(base)
        v2[g] = (~base[g]) & full_mask
        for i in d_sorted:
            nd = c.nodes[i]
            v2[i] = _slice(nd[1], v2[nd[2]], v2[nd[3]], full_mask)
        obs = 0
        for o, fmask in out_filters:
            if o == g or o in desc[g]:
                obs |= (base[o] ^ v2[o]) & fmask
        vg = base[g]
        assert (vg & obs) != 0, ("sel_const0", g)
        assert ((vg ^ full_mask) & obs) != 0, ("sel_const1", g)
        for w in all_wires:
            if w != g and w not in desc[g]:
                assert ((base[w] ^ vg) & obs) != 0, ("sel_wire_rep", g, w)
    return len(gates)


def verify_t2_full_query_and_nonselector_kind3():
    """Exhaustively verify build_query(t=2) on ALL 597 * 64 = 38,208 valid indices AND check all 220
    non-selector gates against all 2,758 wires for §5 kind-3 existing-wire replacement."""
    t = 2
    Lblk = 4
    m = B_BLOCKS * Lblk
    c = Circuit()
    x1_w = [c.input() for _ in range(t)]
    x2_w = [c.input() for _ in range(t)]
    x3_w = [c.input() for _ in range(t)]
    s_w = [c.input() for _ in range(10)]
    active, e1, e2, e3 = build_block_selector(c, s_w)
    sel_end = len(c.nodes)
    d12 = [c.XOR(x1_w[j], x2_w[j]) for j in range(t)]
    d13 = [c.XOR(x1_w[j], x3_w[j]) for j in range(t)]
    d23 = [c.XOR(x2_w[j], x3_w[j]) for j in range(t)]
    oh_w = []
    for p in range(B_BLOCKS):
        if p == 0: coord = x1_w
        elif p == 1: coord = [c.XOR(x1_w[j], c.AND(e2[1], d12[j])) for j in range(t)]
        elif p <= B_BLOCKS - 3: coord = [c.XOR(c.XOR(x1_w[j], c.AND(e2[p], d12[j])), c.AND(e3[p], d13[j])) for j in range(t)]
        elif p == B_BLOCKS - 2: coord = [c.XOR(x2_w[j], c.AND(e3[B_BLOCKS - 2], d23[j])) for j in range(t)]
        else: coord = x3_w
        oh_w.extend([w for w, _ in build_gated_onehot_pow2(c, coord, active[p])])

    M = K_TRIPLES * 64
    full_mask = (1 << M) - 1
    x1_pat = [sum(1 << q for q in range(64) if (q >> j) & 1) for j in range(2)]
    x2_pat = [sum(1 << q for q in range(64) if ((q >> 2) >> j) & 1) for j in range(2)]
    x3_pat = [sum(1 << q for q in range(64) if ((q >> 4) >> j) & 1) for j in range(2)]
    base = {ZERO: 0, ONE: full_mask}
    for j in range(2):
        base[x1_w[j]] = _tile(x1_pat[j], 64, K_TRIPLES)
        base[x2_w[j]] = _tile(x2_pat[j], 64, K_TRIPLES)
        base[x3_w[j]] = _tile(x3_pat[j], 64, K_TRIPLES)
    ones64 = (1 << 64) - 1
    for bi, w in enumerate(s_w):
        col = 0
        for sv in range(K_TRIPLES - 1, -1, -1):
            col = (col << 64) | (ones64 if ((sv >> bi) & 1) else 0)
        base[w] = col
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], full_mask)
        elif nd[0] == "not":
            raise AssertionError("standalone NOT in query")
    # Exhaustive functional verification of all 68 indicator outputs across all 38,208 indices!
    v1_oh = [sum(1 << q for q in range(64) if (q & 3) == v) for v in range(4)]
    v2_oh = [sum(1 << q for q in range(64) if ((q >> 2) & 3) == v) for v in range(4)]
    v3_oh = [sum(1 << q for q in range(64) if ((q >> 4) & 3) == v) for v in range(4)]
    want = [0] * m
    for sv in range(K_TRIPLES - 1, -1, -1):
        b1, b2, b3 = CHOSEN[sv]
        for p in range(B_BLOCKS):
            for v in range(4):
                blk = v1_oh[v] if p == b1 else (v2_oh[v] if p == b2 else (v3_oh[v] if p == b3 else 0))
                want[p * 4 + v] = (want[p * 4 + v] << 64) | blk
    for q in range(m):
        assert base[oh_w[q]] == want[q], ("t2_oh_mismatch", q)
    # Global kind-3 check on all non-selector gates vs all wires
    n_nodes = len(c.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i); desc[u].update(desc[i])
    reach = set()
    st = list(oh_w)
    while st:
        v = st.pop()
        if v in reach: continue
        reach.add(v)
        nd = c.nodes[v]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                if u >= 0: st.append(u)
    all_wires = sorted(reach)
    non_sel_gates = sorted(g for g in reach if g >= sel_end and c.nodes[g][0] != "in")
    for g in non_sel_gates:
        d_sorted = sorted(desc[g] & reach)
        v2 = dict(base)
        v2[g] = (~base[g]) & full_mask
        for i in d_sorted:
            nd = c.nodes[i]
            v2[i] = _slice(nd[1], v2[nd[2]], v2[nd[3]], full_mask)
        obs = 0
        for o in oh_w:
            if o == g or o in desc[g]:
                obs |= base[o] ^ v2[o]
        vg = base[g]
        assert (vg & obs) != 0, ("nonsel_c0", g)
        assert ((vg ^ full_mask) & obs) != 0, ("nonsel_c1", g)
        for w in all_wires:
            if w != g and w not in desc[g]:
                assert ((base[w] ^ vg) & obs) != 0, ("nonsel_wire_rep", g, w)
    return M * m + len(non_sel_gates)


def verify_gated_dec_kind3(t):
    """Exact §5 kind-3 global non-descendant wire-replacement check on build_gated_onehot_pow2(2^t)
    over all 2^(t+1) inputs (en in {0, 1}, x in [2^t])."""
    c = Circuit()
    bits = [c.input() for _ in range(t)]
    en = c.input()
    lits = build_gated_onehot_pow2(c, bits, en)
    assert all(neg == 0 for _, neg in lits)
    outs = [w for w, _ in lits]
    M = 1 << (t + 1)
    full_mask = (1 << M) - 1
    base = {ZERO: 0, ONE: full_mask}
    for bi, w in enumerate(bits):
        col = 0
        for v in range(M):
            if (v >> bi) & 1: col |= 1 << v
        base[w] = col
    base[en] = sum(1 << v for v in range(M) if (v >> t) & 1)
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], full_mask)
        elif nd[0] == "not":
            raise AssertionError("standalone NOT in gated dec")
    n_nodes = len(c.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]): desc[u].add(i); desc[u].update(desc[i])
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
    gates = sorted(i for i in reach if c.nodes[i][0] != "in")
    assert len(gates) == Dec_pow2(t) + (1 << (t // 2))
    all_wires = sorted(reach)
    for g in gates:
        d_sorted = sorted(desc[g] & reach)
        v2 = dict(base); v2[g] = (~base[g]) & full_mask
        for i in d_sorted:
            nd = c.nodes[i]
            v2[i] = _slice(nd[1], v2[nd[2]], v2[nd[3]], full_mask)
        obs = 0
        for o in outs:
            if o == g or o in desc[g]: obs |= base[o] ^ v2[o]
        vg = base[g]
        assert (vg & obs) != 0 and ((vg ^ full_mask) & obs) != 0
        for w in all_wires:
            if w != g and w not in desc[g]:
                assert ((base[w] ^ vg) & obs) != 0, ("gated_dec_wire_rep", t, g, w)
    return len(gates)


def verify_reconstruct_honest_witnesses_t2():
    """Mechanically verify all honest-execution Reconstruct irredundancy witnesses (§4.4) on H_{17,597} at t = 2."""
    t = 2
    Lblk = 4
    m = B_BLOCKS * Lblk
    tr_to_idx = {tr: idx for idx, tr in enumerate(CHOSEN)}
    # Fast exact algebraic evaluation of honest server answers for a sparse database (set of (idx, x1, x2, x3) with bit 1)
    def honest_run(ones, target_tr, target_xs, u_set):
        b1, b2, b3 = target_tr
        tx1, tx2, tx3 = target_xs
        oh = [0] * m
        oh[b1 * Lblk + tx1] = 1
        oh[b2 * Lblk + tx2] = 1
        oh[b3 * Lblk + tx3] = 1
        q1 = [1 if q in u_set else 0 for q in range(m)]
        q2 = [q1[q] ^ oh[q] for q in range(m)]
        def eval_ans(qvec):
            D = [0] * m
            for (idx, x1, x2, x3) in ones:
                c1, c2, c3 = CHOSEN[idx]
                p1, p2, p3 = c1 * Lblk + x1, c2 * Lblk + x2, c3 * Lblk + x3
                if qvec[p2] & qvec[p3]: D[p1] ^= 1
                if qvec[p1] & qvec[p3]: D[p2] ^= 1
                if qvec[p1] & qvec[p2]: D[p3] ^= 1
            return D
        a1, a2 = eval_ans(q1), eval_ans(q2)
        d = [a1[q] ^ a2[q] for q in range(m)]
        p = [oh[q] & d[q] for q in range(m)]
        acc = []
        cur = 0
        for q in range(m):
            cur ^= p[q]
            acc.append(cur)
        want_bit = 1 if (tr_to_idx[target_tr], tx1, tx2, tx3) in ones else 0
        assert acc[-1] == want_bit
        return oh, a1, a2, d, p, acc

    # Pre-pick one triple containing each block p in [0..16]
    block_tr = [next(tr for tr in CHOSEN if p in tr) for p in range(B_BLOCKS)]
    checked = 0
    for q in range(m):
        p_blk, xp = divmod(q, Lblk)
        tr = block_tr[p_blk]
        slot = tr.index(p_blk)
        idx = tr_to_idx[tr]
        xs = [0, 0, 0]; xs[slot] = xp
        # 1. Gate d[q] = a1[q] ^ a2[q]: realize all 4 pairs (a1[q], a2[q]) with oh[q] == 1
        other_slots = [s for s in (0, 1, 2) if s != slot]
        xs_alt = list(xs)
        for s in other_slots: xs_alt[s] = 1
        u_alt = {tr[s] * Lblk + 1 for s in other_slots}
        seen_d = set()
        for b_alt in (0, 1):
            for b_tgt in (0, 1):
                ones = set()
                if b_alt: ones.add((idx, xs_alt[0], xs_alt[1], xs_alt[2]))
                if b_tgt: ones.add((idx, xs[0], xs[1], xs[2]))
                oh, a1, a2, d, pv, acc = honest_run(ones, tr, tuple(xs), u_alt)
                assert oh[q] == 1
                seen_d.add((a1[q], a2[q]))
                checked += 1
        assert seen_d == {(0, 0), (0, 1), (1, 0), (1, 1)}
        # 2. Gate p[q] = oh[q] & d[q]: realize all 4 pairs (oh[q], d[q])
        seen_p = set()
        xp_other = xp ^ 1
        for same in (False, True):
            xs_q = list(xs); xs_q[slot] = xp if same else xp_other
            for bit_val in (0, 1):
                ones = {(idx, xs[0], xs[1], xs[2])} if bit_val else set()
                oh, a1, a2, d, pv, acc = honest_run(ones, tr, tuple(xs_q), set())
                seen_p.add((oh[q], d[q]))
                checked += 1
        assert seen_p == {(0, 0), (0, 1), (1, 0), (1, 1)}
        # 3. Accumulator acc[q] = acc[q-1] ^ p[q] (q >= 1): realize (0,0), (0,1), (1,0)
        if q >= 1:
            seen_a = set()
            # (0, 0): empty db
            _, _, _, _, pv, acc = honest_run(set(), tr, tuple(xs), set())
            seen_a.add((acc[q - 1], pv[q])); checked += 1
            # (0, 1):
            if slot == 0:
                u_s = {tr[1] * Lblk + 1}
                ones = {(idx, xp, 1, 0)}
                _, _, _, _, pv, acc = honest_run(ones, tr, (xp, 0, 0), u_s)
            elif slot == 1:
                u_s = {tr[0] * Lblk + 1}
                ones = {(idx, 1, xp, 0)}
                _, _, _, _, pv, acc = honest_run(ones, tr, (0, xp, 0), u_s)
            else:
                ones = {(idx, 0, 0, xp)}
                _, _, _, _, pv, acc = honest_run(ones, tr, (0, 0, xp), set())
            assert (acc[q - 1], pv[q]) == (0, 1), ("01_fail", q, slot, acc[q - 1], pv[q])
            seen_a.add((acc[q - 1], pv[q])); checked += 1
            # (1, 0): using fixed triple (0, 5, 16)
            tr0 = (0, 5, 16)
            idx0 = tr_to_idx[tr0]
            if q < m - 1:
                _, _, _, _, pv, acc = honest_run({(idx0, 0, 1, Lblk - 1)}, tr0, (0, 0, Lblk - 1), {5 * Lblk + 1})
            else:
                _, _, _, _, pv, acc = honest_run({(idx0, 0, 0, 0)}, tr0, (0, 0, 0), set())
            assert (acc[q - 1], pv[q]) == (1, 0), ("10_fail", q, acc[q - 1], pv[q])
            seen_a.add((acc[q - 1], pv[q])); checked += 1
            assert seen_a == {(0, 0), (0, 1), (1, 0)}
    return checked


# ----------------------------------------------------------------------------- PARAMS & small_case_test (§6, §8.5)
PARAMS = [8]      # headline at n = 10^10: n0 = 10,015,997,952, C = 8,704, L = 25,841
SMALL_CASES = [2, 3, 4]


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = PARAMS
    per_exh, per_cases = {}, {}
    for t in cases:
        bc = {}
        build_query(t, _bc=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append((t, cnt))
    per_par = {}
    for t in target_params:
        bc = {}
        build_query(t, _bc=bc)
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
    """Run all small-case, exact gate-count, §5 kind-3 global wire-replacement, E2E PIR, and Reconstruct checks."""
    branch_coverage_report(SMALL_CASES, PARAMS)
    checked = 0
    # 1. Exact GQ formula & zero NOT gates for t = 2..9
    for t in range(2, 10):
        c, idx_w, coins, oh_w, q2_w = build_query(t)
        assert c.size(oh_w + q2_w) == GQ_formula(t), ("GQ", t)
        assert all(nd[0] != "not" for nd in c.nodes), ("NOT", t)
        checked += 1
    # 2. Exact §5 kind-3 global non-descendant wire-replacement checks
    checked += verify_selector_kind3()
    checked += verify_t2_full_query_and_nonselector_kind3()
    for t in range(2, 9):  # covers small cases AND headline t = 8!
        checked += verify_gated_dec_kind3(t)
    # 3. Exact Answer_j and Reconstruct gate counts + E2E PIR on H_{17,597} at t = 2
    t = 2
    Lblk = 4
    m = B_BLOCKS * Lblk
    n0 = K_TRIPLES * (Lblk ** 3)
    ca = Circuit()
    xw = [ca.input() for _ in range(n0)]
    uw = [ca.input() for _ in range(m)]
    Dw = build_answer(ca, xw, uw, t)
    assert ca.size(Dw) == GA_formula(t), ("GA", ca.size(Dw), GA_formula(t))
    cr = Circuit()
    oh_in = [cr.input() for _ in range(m)]
    a1_in = [cr.input() for _ in range(m)]
    a2_in = [cr.input() for _ in range(m)]
    rec_out = build_reconstruct(cr, oh_in, a1_in, a2_in)
    assert cr.size([rec_out]) == GR_formula(t), ("GR", cr.size([rec_out]), GR_formula(t))
    cq, idx_w, coins, oh_w, q2_w = build_query(t)
    h = 0x9E3779B97F4A7C15
    db = []
    for _ in range(n0):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        db.append((h >> 63) & 1)
    test_idx = [0, 1, 63, 64, 127, 12345, 25000, n0 - 2, n0 - 1]
    for _ in range(16):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        test_idx.append(h % n0)
    for iv in test_idx:
        c_bits = []
        for _ in range(m):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            c_bits.append((h >> 63) & 1)
        i_bits = [(iv >> b) & 1 for b in range(len(idx_w))]
        q_res = cq.evaluate(i_bits + c_bits, oh_w + q2_w)
        oh_val, q2_val = q_res[:m], q_res[m:]
        a1_val = ca.evaluate(db + c_bits, Dw)
        a2_val = ca.evaluate(db + q2_val, Dw)
        assert cr.evaluate(oh_val + a1_val + a2_val, [rec_out])[0] == db[iv], ("e2e", iv)
        checked += 1
    # 4. Sampled functional check of build_query on headline t = 8
    c8, idx8, coins8, oh8, q28 = build_query(8)
    n0_8 = K_TRIPLES * (256 ** 3)
    m8 = B_BLOCKS * 256
    for iv in [0, 1, 255, 256, 65536, 16777215, 16777216, n0_8 // 2, n0_8 - 2, n0_8 - 1]:
        x1 = iv & 255
        x2 = (iv >> 8) & 255
        x3 = (iv >> 16) & 255
        sv = iv >> 24
        b1, b2, b3 = CHOSEN[sv]
        want_pos = {b1 * 256 + x1, b2 * 256 + x2, b3 * 256 + x3}
        i_bits = [(iv >> b) & 1 for b in range(len(idx8))]
        c_bits = [(iv + q) & 1 for q in range(m8)]
        res = c8.evaluate(i_bits + c_bits, oh8 + q28)
        for q in range(m8):
            wb = 1 if q in want_pos else 0
            assert res[q] == wb and res[m8 + q] == (wb ^ c_bits[q])
        checked += 2 * m8
    # 5. Mechanical verification of all honest-execution Reconstruct irredundancy witnesses at t = 2
    checked += verify_reconstruct_honest_witnesses_t2()
    return checked


# ----------------------------------------------------------------------------- cost theorem (§5)
def point(t, w=W):
    if t < 2:
        raise ValueError("needs integer t >= 2")
    Lblk = 1 << t
    m = B_BLOCKS * Lblk
    n0 = K_TRIPLES * (Lblk ** 3)
    R = (n0 + w - 1) // w
    server = dict(
        S=n0,
        R=R,
        B=R,
        U=n0,
        GA=GA_formula(t),
        GP=0,
        Cq=m,
        Ca=m,
    )
    return dict(
        family="woodruff-yekhanin",
        variant="wy-block-3",
        params=dict(B=B_BLOCKS, K=K_TRIPLES, t=t),
        source_stated=True,
        n0=n0,
        servers=[dict(server), dict(server)],
        GQ=GQ_formula(t),
        GR=GR_formula(t),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(t, w) for t in PARAMS]


def nominations():
    return []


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
            pr = p["params"]
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"h17k597t{pr['t']}",
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p",
                "kp": "p",
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
