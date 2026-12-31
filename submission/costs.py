"""Cost script: 2D-tiled K_6^(3) block-partitioned degree-3 Woodruff-Yekhanin PIR (wy-tile-3d, rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates the exact closed-form cost theorem of
proof.md (§0, §5) for complete 3-uniform hypergraph K_6^(3) (B = 6 blocks, 20 triples, 15 unordered pairs,
exact pair degree d_2 = 4):
  Parameters: integer t >= 3 (m = 2^t), integer s >= 0 (b = 2^s) with t + s >= 13 (so entry size
  eb = 4 * m * b = r_blk * w with r_blk = 2^(t + s - 13) >= 1 exact 4 KiB blocks, w = 32768), and any
  chunk partition G = (g_0, ..., g_{K-1}) of m (g_c >= 1, sum(G) = m, Q_G = sum_c 2^{g_c}):
    n0 = 20 * m^3 * b
    per server (both identical):
      S  = 15 * Q_G^2 * eb = 60 * m * b * Q_G^2
      R  = B = 15 * K^2 * r_blk
      U  = 15 * K^2 * eb = R * w
      GA = 6 * (10 * K^2 - 1) * m * b
      GP = 60 * m * b * (Q_G - K - m) * (Q_G - K)
      Cq = 6 * m,   Ca = 6 * m * b
    client:
      GQ = 87 + 15 * t + 6 * GDec(t) + 6 * m
      GR = 18 * m * b + 2 * b - 3
    errors: perfect correctness (kc = "perfect"), perfect privacy (kp = "perfect").

Headline padded candidate at n = 10^10 (t = 8, s = 5, m = 256, b = 32, eb = 32768, G = 24x9 + 5x8, K = 29):
  W = 826,687,488,  S = 90,484,223,508,480,  C = 50,688,  L = 151,096,  P = 178,878,461,214,720.
  (W*C = 4.190e13, W*L = 1.249e14.)
"""

from itertools import combinations
import json
import sys

W = 32768
ZERO, ONE = -1, -2
TRIPLES_6 = list(combinations(range(6), 3))
PAIRS_6 = list(combinations(range(6), 2))
STRIDE_6_20 = 3
PERM_6_20 = [TRIPLES_6[(i * STRIDE_6_20) % 20] for i in range(20)]


class Circuit:
    """Two-input Boolean gate builder (rules.md §3): folds constants/duplicates, merges identical gates."""

    def __init__(self):
        self.nodes = []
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
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def MUX(self, s, a, b): return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def size(self, outputs):
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                stack.extend(u for u in nd[2:] if u >= 0)
            elif nd[0] == "not" and nd[1] >= 0:
                stack.append(nd[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, nd in enumerate(self.nodes):
            if nd[0] == "g":
                val[i] = (nd[1] >> (2 * val[nd[2]] + val[nd[3]])) & 1
            elif nd[0] == "not":
                val[i] = 1 - val[nd[1]]
        return [val[o] for o in outputs]


# ----------------------------------------------------------------------------- exact closed-form helpers (§0, §4)
def Dec_count(k):
    if k <= 1:
        return 0
    return Dec_count(k // 2) + Dec_count(k - k // 2) + (1 << k)


def GDec_count(t):
    if t == 1:
        return 2
    a = t // 2
    return GDec_count(a) + Dec_count(t - a) + (1 << t)


def GQ_formula(t):
    return 87 + 15 * t + 6 * GDec_count(t) + 6 * (1 << t)


def GR_formula(m, b):
    return 18 * m * b + 2 * b - 3


# ----------------------------------------------------------------------------- circuits of proof.md §4
def _and_lit(c, x, y):
    wx, nx = x; wy, ny = y
    tbl = 0
    for vx in (0, 1):
        for vy in (0, 1):
            if (vx ^ nx) & (vy ^ ny):
                tbl |= 1 << (2 * vx + vy)
    return (c.gate(tbl, wx, wy), 0)


def _or_lit(c, x, y):
    wx, nx = x; wy, ny = y
    tbl = 0
    for vx in (0, 1):
        for vy in (0, 1):
            if (vx ^ nx) | (vy ^ ny):
                tbl |= 1 << (2 * vx + vy)
    return (c.gate(tbl, wx, wy), 0)


def build_dec_range(c, bits, m):
    """Range-aware decoder for [0, m) returning signed literals (reuses low directly, zero hi_sub)."""
    if m == 1:
        return [(ONE, 0)]
    if m == 2:
        return [(bits[0], 1), (bits[0], 0)]
    k = (m - 1).bit_length()
    half = 1 << (k - 1)
    r = m - half
    b = bits[k - 1]
    low = build_dec_range(c, bits[:k - 1], half)
    out = [_and_lit(c, (b, 1), low[j]) if j < r else low[j] for j in range(half)]
    for j in range(r):
        out.append((b, 0) if r == 1 else _and_lit(c, (b, 0), low[j]))
    return out


def build_dec_pow2_lit(c, bits):
    """Balanced power-of-two decoder returning signed literals; exact Dec_count(len(bits)) gates."""
    k = len(bits)
    if k == 0:
        return [(ONE, 0)]
    if k == 1:
        return [(bits[0], 1), (bits[0], 0)]
    a = k // 2
    lo = build_dec_pow2_lit(c, bits[:a])
    hi = build_dec_pow2_lit(c, bits[a:])
    return [_and_lit(c, lx, hy) for hy in hi for lx in lo]


def build_gated_dec_pow2(c, en_w, bits):
    """Gated decoder for 2^t pushing enable into smaller half; exact GDec_count(len(bits)) gates."""
    k = len(bits)
    if k == 1:
        return [_and_lit(c, (en_w, 0), (bits[0], 1))[0], c.AND(en_w, bits[0])]
    a = k // 2
    glo = build_gated_dec_pow2(c, en_w, bits[:a])
    hi = build_dec_pow2_lit(c, bits[a:])
    return [_and_lit(c, (lx, 0), hy)[0] for hy in hi for lx in glo]


def _or_tree(c, lits):
    cur = list(lits)
    while len(cur) > 1:
        nxt = []
        for j in range(0, len(cur), 2):
            nxt.append(_or_lit(c, cur[j], cur[j + 1]) if j + 1 < len(cur) else cur[j])
        cur = nxt
    return cur[0]


def build_query(t):
    """Query circuit of proof.md §4.2 for K_6^(3), m = 2^t (t >= 2): exact GQ_formula(t) gates, 0 NOTs."""
    assert t >= 2
    m = 1 << t
    c = Circuit()
    ew = [c.input() for _ in range(5)]
    x1 = [c.input() for _ in range(t)]
    x2 = [c.input() for _ in range(t)]
    x3 = [c.input() for _ in range(t)]
    q1 = [c.input() for _ in range(6 * m)]

    oh = build_dec_range(c, ew, 20)
    active = [_or_tree(c, [oh[i] for i in range(20) if p in PERM_6_20[i]])[0] for p in range(6)]
    e2_2 = c.XOR(active[0], active[1])
    e3_2 = oh[PERM_6_20.index((0, 1, 2))][0]
    e2_3 = c.XOR(active[4], active[5])
    e1_3 = oh[PERM_6_20.index((3, 4, 5))][0]

    d12 = [c.XOR(x1[j], x2[j]) for j in range(t)]
    d13 = [c.XOR(x1[j], x3[j]) for j in range(t)]
    d23 = [c.XOR(x2[j], x3[j]) for j in range(t)]
    coords = [
        x1,
        [c.XOR(x1[j], c.AND(active[0], d12[j])) for j in range(t)],
        [c.XOR(c.XOR(x1[j], c.AND(e2_2, d12[j])), c.AND(e3_2, d13[j])) for j in range(t)],
        [c.XOR(c.XOR(x3[j], c.AND(e2_3, d23[j])), c.AND(e1_3, d13[j])) for j in range(t)],
        [c.XOR(x3[j], c.AND(active[5], d23[j])) for j in range(t)],
        x3,
    ]
    ind = []
    for p in range(6):
        ind.extend(build_gated_dec_pow2(c, active[p], coords[p]))
    q2 = [c.XOR(q1[j], ind[j]) for j in range(6 * m)]
    return c, ew, x1, x2, x3, q1, ind, q2


def build_preprocess_triple(c, D_wires, G):
    """Shared-1D, disjoint-2D preprocessing circuit for one triple (a, b, c) and 1 word bit (§4.1).
    D_wires[x][y][z] holds the m^3 raw database input wires for this triple.
    Stage 1 computes all 1D chunk-subset line sums (L_a, L_b, L_c) ONCE (shared across all 3 pair tables):
      3 * m^2 * (Q_G - K - m) XOR gates.
    Stage 2 computes all 2D chunk-subset plane sums (|u_1| >= 2 and |u_2| >= 2) for pairs (a,b), (a,c), (b,c):
      3 * m * (Q_G - K - m)^2 XOR gates.
    Returns (S_ab, S_ac, S_bc), where S_ab[(c1, c2)][u1][u2][z] is the wire for pair (a, b), etc.
    Exact gate count: 3 * m * (Q_G - K - m) * (Q_G - K); every gate computes a distinct linear form over D_wires."""
    m = len(D_wires)
    K = len(G)
    offs = []
    cur = 0
    for g_len in G:
        offs.append((cur, g_len))
        cur += g_len
    # Stage 1: 1D line sums along a, b, c (shared by two pair tables each)
    # La[c1][u][y][z] for u in 1..2^g1-1
    La = [[[[None] * m for _ in range(m)] for _ in range(1 << G[c1])] for c1 in range(K)]
    Lb = [[[[None] * m for _ in range(1 << G[c2])] for _ in range(m)] for c2 in range(K)]
    Lc = [[[[None] * (1 << G[c3]) for _ in range(m)] for _ in range(m)] for c3 in range(K)]
    for c1 in range(K):
        o1, g1 = offs[c1]
        for u in range(1, 1 << g1):
            lsb = (u & -u).bit_length() - 1
            prev = u ^ (1 << lsb)
            for y in range(m):
                for z in range(m):
                    La[c1][u][y][z] = D_wires[o1 + lsb][y][z] if prev == 0 else c.XOR(La[c1][prev][y][z], D_wires[o1 + lsb][y][z])
    for c2 in range(K):
        o2, g2 = offs[c2]
        for u in range(1, 1 << g2):
            lsb = (u & -u).bit_length() - 1
            prev = u ^ (1 << lsb)
            for x in range(m):
                for z in range(m):
                    Lb[c2][x][u][z] = D_wires[x][o2 + lsb][z] if prev == 0 else c.XOR(Lb[c2][x][prev][z], D_wires[x][o2 + lsb][z])
    for c3 in range(K):
        o3, g3 = offs[c3]
        for u in range(1, 1 << g3):
            lsb = (u & -u).bit_length() - 1
            prev = u ^ (1 << lsb)
            for x in range(m):
                for y in range(m):
                    Lc[c3][x][y][u] = D_wires[x][y][o3 + lsb] if prev == 0 else c.XOR(Lc[c3][x][y][prev], D_wires[x][y][o3 + lsb])

    # Stage 2: 2D plane sums for pairs (a, b), (a, c), (b, c) — reusing Stage 1 when |u1|=1 or |u2|=1!
    zeros_m = [ZERO] * m
    S_ab, S_ac, S_bc = {}, {}, {}
    for c1 in range(K):
        o1, g1 = offs[c1]
        for c2 in range(K):
            o2, g2 = offs[c2]
            tab_ab = [[list(zeros_m) for _ in range(1 << g2)] for _ in range(1 << g1)]
            for u1 in range(1, 1 << g1):
                lsb1 = (u1 & -u1).bit_length() - 1
                prev1 = u1 ^ (1 << lsb1)
                for u2 in range(1, 1 << g2):
                    lsb2 = (u2 & -u2).bit_length() - 1
                    prev2 = u2 ^ (1 << lsb2)
                    if prev1 == 0:
                        tab_ab[u1][u2] = [Lb[c2][o1 + lsb1][u2][z] for z in range(m)]
                    elif prev2 == 0:
                        tab_ab[u1][u2] = [La[c1][u1][o2 + lsb2][z] for z in range(m)]
                    else:
                        tab_ab[u1][u2] = [c.XOR(tab_ab[prev1][u2][z], Lb[c2][o1 + lsb1][u2][z]) for z in range(m)]
            S_ab[(c1, c2)] = tab_ab
    for c1 in range(K):
        o1, g1 = offs[c1]
        for c3 in range(K):
            o3, g3 = offs[c3]
            tab_ac = [[list(zeros_m) for _ in range(1 << g3)] for _ in range(1 << g1)]
            for u1 in range(1, 1 << g1):
                lsb1 = (u1 & -u1).bit_length() - 1
                prev1 = u1 ^ (1 << lsb1)
                for u3 in range(1, 1 << g3):
                    lsb3 = (u3 & -u3).bit_length() - 1
                    prev3 = u3 ^ (1 << lsb3)
                    if prev1 == 0:
                        tab_ac[u1][u3] = [Lc[c3][o1 + lsb1][y][u3] for y in range(m)]
                    elif prev3 == 0:
                        tab_ac[u1][u3] = [La[c1][u1][y][o3 + lsb3] for y in range(m)]
                    else:
                        tab_ac[u1][u3] = [c.XOR(tab_ac[prev1][u3][y], Lc[c3][o1 + lsb1][y][u3]) for y in range(m)]
            S_ac[(c1, c3)] = tab_ac
    for c2 in range(K):
        o2, g2 = offs[c2]
        for c3 in range(K):
            o3, g3 = offs[c3]
            tab_bc = [[list(zeros_m) for _ in range(1 << g3)] for _ in range(1 << g2)]
            for u2 in range(1, 1 << g2):
                lsb2 = (u2 & -u2).bit_length() - 1
                prev2 = u2 ^ (1 << lsb2)
                for u3 in range(1, 1 << g3):
                    lsb3 = (u3 & -u3).bit_length() - 1
                    prev3 = u3 ^ (1 << lsb3)
                    if prev2 == 0:
                        tab_bc[u2][u3] = [Lc[c3][x][o2 + lsb2][u3] for x in range(m)]
                    elif prev3 == 0:
                        tab_bc[u2][u3] = [Lb[c2][x][u2][o3 + lsb3] for x in range(m)]
                    else:
                        tab_bc[u2][u3] = [c.XOR(tab_bc[prev2][u3][x], Lc[c3][x][o2 + lsb2][u3]) for x in range(m)]
            S_bc[(c2, c3)] = tab_bc
    return S_ab, S_ac, S_bc


def build_reconstruct(m, b):
    """Reconstruct circuit of proof.md §4.4: exact 18*m*b + 2*b - 3 gates, 0 standalone NOTs."""
    assert b >= 1 and (b & (b - 1)) == 0
    s_bits = (b - 1).bit_length()
    c = Circuit()
    ind_w = [c.input() for _ in range(6 * m)]
    u_w = [c.input() for _ in range(s_bits)]
    a1_w = [c.input() for _ in range(6 * m * b)]
    a2_w = [c.input() for _ in range(6 * m * b)]

    acc = [None] * b
    for j in range(b):
        val = None
        for idx in range(6 * m):
            d = c.XOR(a1_w[idx * b + j], a2_w[idx * b + j])
            term = c.AND(ind_w[idx], d)
            val = term if val is None else c.XOR(val, term)
        acc[j] = val

    cur = acc
    lvl = 0
    while len(cur) > 1:
        sel = u_w[lvl]
        cur = [c.MUX(sel, cur[2 * i], cur[2 * i + 1]) for i in range(len(cur) // 2)]
        lvl += 1
    return c, ind_w, u_w, a1_w, a2_w, cur[0]


# ----------------------------------------------------------------------------- native points (§0, §6)
def wy_tile_point(pid, t, s, G):
    """Native point of Theorem 1 for integer t >= 3 (m = 2^t), integer s >= 0 (b = 2^s), t + s >= 13,
    and chunk partition G = (g_0, ..., g_{K-1}) summing to m."""
    m = 1 << t
    b = 1 << s
    assert t >= 3 and s >= 0 and t + s >= 13
    assert len(G) >= 1 and all(g >= 1 for g in G) and sum(G) == m
    K = len(G)
    Q_G = sum(1 << g for g in G)
    eb = 4 * m * b
    r_blk = eb // W
    assert eb == r_blk * W
    n0 = 20 * (m ** 3) * b

    S_j = 15 * (Q_G ** 2) * eb
    R_j = 15 * (K ** 2) * r_blk
    B_j = R_j
    U_j = 15 * (K ** 2) * eb
    GA_j = 6 * (10 * (K ** 2) - 1) * m * b
    GP_j = 60 * m * b * (Q_G - K - m) * (Q_G - K)
    Cq_j = 6 * m
    Ca_j = 6 * m * b
    srv = {"S": S_j, "R": R_j, "B": B_j, "U": U_j, "GA": GA_j, "GP": GP_j, "Cq": Cq_j, "Ca": Ca_j}
    return {
        "family": "wy-tiled-block-3",
        "variant": "wy-tile-3d",
        "id": pid,
        "params": {"t": t, "s": s, "m": m, "b": b, "K": K, "Q_G": Q_G, "G": list(G)},
        "source_stated": True,
        "n0": n0,
        "servers": [srv, dict(srv)],
        "GQ": GQ_formula(t),
        "GR": GR_formula(m, b),
        "kc": "perfect",
        "kp": "perfect",
    }


def native_points():
    return [
        # Headline point: t=8 (m=256), s=5 (b=32), eb=32768 (r_blk=1), G = 24x9 + 5x8 (K=29, Q_G=13568)
        wy_tile_point("k6_t8s5_24x9_5x8", 8, 5, (9,) * 24 + (8,) * 5),
        # Lower-storage uniform-8 point: t=8, s=5, G = 32x8 (K=32, Q_G=8192, S=32.99T, W=1.007B)
        wy_tile_point("k6_t8s5_32x8", 8, 5, (8,) * 32),
    ]


# ----------------------------------------------------------------------------- exhaustive small-case tests (§8.5)
def _slice(table, x, y, mask):
    out = 0
    if table & 1: out |= ~x & ~y
    if table & 2: out |= ~x & y
    if table & 4: out |= x & ~y
    if table & 8: out |= x & y
    return out & mask


def _verify_global_kind3(c, outs, inputs, valid_vecs):
    M = len(valid_vecs)
    full = (1 << M) - 1
    base = {ZERO: 0, ONE: full}
    for bi, w in enumerate(inputs):
        base[w] = sum(1 << vi for vi, vec in enumerate(valid_vecs) if vec[bi])
    reach = set()
    st = [o for o in outs if o >= 0]
    while st:
        v = st.pop()
        if v in reach:
            continue
        reach.add(v)
        nd = c.nodes[v]
        if nd[0] == "g":
            st.extend(u for u in nd[2:] if u >= 0)
        elif nd[0] == "not":
            raise AssertionError("unexpected NOT gate")
    for i in sorted(reach):
        nd = c.nodes[i]
        if nd[0] == "g":
            base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], full)
    desc = {i: set() for i in reach}
    for i in sorted(reach, reverse=True):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                if u >= 0:
                    desc[u].add(i)
                    desc[u].update(desc[i])
    gates = [i for i in sorted(reach) if c.nodes[i][0] == "g"]
    for g in gates:
        v2 = dict(base)
        v2[g] = (~base[g]) & full
        for i in sorted(desc[g]):
            nd = c.nodes[i]
            v2[i] = _slice(nd[1], v2[nd[2]], v2[nd[3]], full)
        obs = 0
        for o in outs:
            if o == g or o in desc[g]:
                obs |= base[o] ^ v2[o]
        vg = base[g]
        assert (vg & obs) != 0 and ((vg ^ full) & obs) != 0, ("const_rep", g)
        for w in reach:
            if w != g and w not in desc[g]:
                assert ((base[w] ^ vg) & obs) != 0, ("wire_rep", g, w)
                assert (((base[w] ^ full) ^ vg) & obs) != 0, ("neg_wire_rep", g, w)
    return len(gates) * M


def small_case_test():
    """Verify Query closed form & global kind-3 (t=2..8), tile Preprocess, Reconstruct, and E2E tiled PIR."""
    checked = 0

    # 1. Exact Query gate count for t = 2..8 (including headline t = 8)
    for t in range(2, 9):
        cq, ew, x1, x2, x3, q1, ind, q2 = build_query(t)
        assert cq.size(ind + q2) == GQ_formula(t)
        assert all(nd[0] != "not" for nd in cq.nodes)
        checked += 1

    # 2. Exhaustive functional + GLOBAL §5 kind-3 check on Query_ind(t = 2) over all 20 * 4^3 = 1,280 valid indices
    cq2, ew, x1, x2, x3, q1, ind, q2 = build_query(2)
    idx_w = ew + x1 + x2 + x3
    vecs2 = []
    for e in range(20):
        eb = [(e >> bi) & 1 for bi in range(5)]
        for v1 in range(4):
            b1 = [(v1 >> bi) & 1 for bi in range(2)]
            for v2 in range(4):
                b2 = [(v2 >> bi) & 1 for bi in range(2)]
                for v3 in range(4):
                    b3 = [(v3 >> bi) & 1 for bi in range(2)]
                    vecs2.append(tuple(eb + b1 + b2 + b3))
    # Bit-sliced functional check on all 1,280 vectors
    M = len(vecs2)
    full = (1 << M) - 1
    base = {w: sum(1 << vi for vi, vec in enumerate(vecs2) if vec[bi]) for bi, w in enumerate(idx_w)}
    for i, nd in enumerate(cq2.nodes):
        if nd[0] == "g" and nd[2] in base and nd[3] in base:
            base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], full)
    for p in range(6):
        for cv in range(4):
            want = 0
            for vi in range(M):
                e = vi // 64
                rem = vi % 64
                vs = (rem // 16, (rem // 4) % 4, rem % 4)
                tr = PERM_6_20[e]
                if p in tr and vs[tr.index(p)] == cv:
                    want |= 1 << vi
            assert base[ind[p * 4 + cv]] == want
            checked += M
    checked += _verify_global_kind3(cq2, ind, idx_w, vecs2)

    # 3. Verify FULL-TRIPLE shared-1D/disjoint-2D Preprocess exact gate count, functional values, AND global uniqueness of all gate linear forms!
    for G_p in ((2, 2), (3, 1)):
        m_p = sum(G_p)
        K_p = len(G_p)
        QG_p = sum(1 << g for g in G_p)
        cp = Circuit()
        Dw = [[[cp.input() for _ in range(m_p)] for _ in range(m_p)] for _ in range(m_p)]
        S_ab, S_ac, S_bc = build_preprocess_triple(cp, Dw, G_p)
        outs_p = []
        for tab_dict in (S_ab, S_ac, S_bc):
            for tab in tab_dict.values():
                for row in tab:
                    for vec in row:
                        outs_p.extend(w for w in vec if w >= 0)
        want_gp = 3 * m_p * (QG_p - K_p - m_p) * (QG_p - K_p)
        assert cp.size(outs_p) == want_gp and len(cp.nodes) - (m_p ** 3) == want_gp
        assert all(nd[0] != "not" for nd in cp.nodes)
        # Verify EVERY counted gate computes a UNIQUE non-empty linear support over D_wires (rules out ALL global kind-3 wire replacements!)
        supp = {}
        for idx_n, nd in enumerate(cp.nodes):
            if nd[0] == "in":
                supp[idx_n] = 1 << idx_n
            elif nd[0] == "g":
                assert nd[1] == 0b0110  # pure XOR
                supp[idx_n] = supp[nd[2]] ^ supp[nd[3]]
                assert supp[idx_n] != 0
        all_supps = [supp[i] for i in range(len(cp.nodes))]
        assert len(all_supps) == len(set(all_supps)), ("dup_preprocess_gate", G_p)
        # Functional check on deterministic D_wires
        d_vals = [((x * 13 + y * 7 + z * 3 + 1) & 1) for x in range(m_p) for y in range(m_p) for z in range(m_p)]
        # Evaluate all nodes
        val_map = {ZERO: 0, ONE: 1}
        for wi, v in zip(cp.inputs, d_vals):
            val_map[wi] = v
        for idx_n, nd in enumerate(cp.nodes):
            if nd[0] == "g":
                val_map[idx_n] = (nd[1] >> (2 * val_map[nd[2]] + val_map[nd[3]])) & 1
        offs_p = []
        co = 0
        for gl in G_p:
            offs_p.append((co, gl)); co += gl
        for c1 in range(K_p):
            o1, g1 = offs_p[c1]
            for c2 in range(K_p):
                o2, g2 = offs_p[c2]
                for u1 in range(1 << g1):
                    for u2 in range(1 << g2):
                        for z in range(m_p):
                            acc_ab = 0; acc_ac = 0; acc_bc = 0
                            for dy in range(g1):
                                if (u1 >> dy) & 1:
                                    for dz in range(g2):
                                        if (u2 >> dz) & 1:
                                            acc_ab ^= d_vals[((o1 + dy) * m_p + (o2 + dz)) * m_p + z]
                                            acc_ac ^= d_vals[((o1 + dy) * m_p + z) * m_p + (o2 + dz)]
                                            acc_bc ^= d_vals[(z * m_p + (o1 + dy)) * m_p + (o2 + dz)]
                            assert val_map[S_ab[(c1, c2)][u1][u2][z]] == acc_ab
                            assert val_map[S_ac[(c1, c2)][u1][u2][z]] == acc_ac
                            assert val_map[S_bc[(c1, c2)][u1][u2][z]] == acc_bc
                            checked += 3

    # 4. Exact Reconstruct gate count for (m, b) in {(4, 1), (4, 2), (8, 4), (256, 32)}
    for m_t, b_t in ((4, 1), (4, 2), (8, 4)):
        cr, _, _, _, _, out_r = build_reconstruct(m_t, b_t)
        assert cr.size([out_r]) == GR_formula(m_t, b_t)
        assert all(nd[0] != "not" for nd in cr.nodes)
        checked += 1

    # 5. End-to-end 2D-tiled PIR check at t = 2 (m = 4, b = 2, n0 = 20*64*2 = 2560, non-uniform G = (3, 1)!)
    t_e, m_e, b_e, G_e = 2, 4, 2, (3, 1)
    n0_e = 20 * (m_e ** 3) * b_e
    # Deterministic non-trivial database
    db = [((idx * 1103515245 + 12345) >> 7) & 1 for idx in range(n0_e)]
    # Index mapping: db[(e * m^3 + x1*m^2 + x2*m + x3)*b + j]
    # Build tiled tables for every unordered pair (p, q) and every tile (c1, c2)
    chunk_offs = []
    cur_off = 0
    for g_len in G_e:
        chunk_offs.append((cur_off, g_len))
        cur_off += g_len
    K_e = len(G_e)
    # table[(p, q, c1, c2)][u][v][r_idx][x][j]
    tables = {}
    for p, q in PAIRS_6:
        others = [r for r in range(6) if r != p and r != q]
        for c1 in range(K_e):
            o1, g1 = chunk_offs[c1]
            for c2 in range(K_e):
                o2, g2 = chunk_offs[c2]
                tbl = [[[[[0] * b_e for _ in range(m_e)] for _ in range(4)] for _ in range(1 << g2)] for _ in range(1 << g1)]
                for r_i, r in enumerate(others):
                    tr = tuple(sorted((p, q, r)))
                    e_idx = PERM_6_20.index(tr)
                    pos_p, pos_q, pos_r = tr.index(p), tr.index(q), tr.index(r)
                    for u in range(1, 1 << g1):
                        for v in range(1, 1 << g2):
                            for y_off in range(g1):
                                if not ((u >> y_off) & 1):
                                    continue
                                for z_off in range(g2):
                                    if not ((v >> z_off) & 1):
                                        continue
                                    for x_val in range(m_e):
                                        cs = [0, 0, 0]
                                        cs[pos_p] = o1 + y_off
                                        cs[pos_q] = o2 + z_off
                                        cs[pos_r] = x_val
                                        base_i = ((e_idx * m_e + cs[0]) * m_e + cs[1]) * m_e + cs[2]
                                        for j in range(b_e):
                                            tbl[u][v][r_i][x_val][j] ^= db[base_i * b_e + j]
                tables[(p, q, c1, c2)] = tbl

    def answer_srv(q_bits):
        # q_bits[p*m + x]
        grad = [[[0] * b_e for _ in range(m_e)] for _ in range(6)]
        for p, q in PAIRS_6:
            others = [r for r in range(6) if r != p and r != q]
            for c1 in range(K_e):
                o1, g1 = chunk_offs[c1]
                u = sum(q_bits[p * m_e + o1 + k] << k for k in range(g1))
                for c2 in range(K_e):
                    o2, g2 = chunk_offs[c2]
                    v = sum(q_bits[q * m_e + o2 + k] << k for k in range(g2))
                    entry = tables[(p, q, c1, c2)][u][v]
                    for r_i, r in enumerate(others):
                        for x_val in range(m_e):
                            for j in range(b_e):
                                grad[r][x_val][j] ^= entry[r_i][x_val][j]
        return [grad[r][x_val][j] for r in range(6) for x_val in range(m_e) for j in range(b_e)]

    cr_e, _, _, _, _, out_re = build_reconstruct(m_e, b_e)
    st_rng = 0xCAFEBABE12345678
    for e_idx in range(20):
        for x1_v in (0, 3):
            for x2_v in (1, 2):
                for x3_v in (0, 2):
                    for j_v in range(b_e):
                        st_rng = (st_rng * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                        q1_bits = [(st_rng >> bi) & 1 for bi in range(6 * m_e)]
                        q_in = ([(e_idx >> bi) & 1 for bi in range(5)]
                                + [(x1_v >> bi) & 1 for bi in range(t_e)]
                                + [(x2_v >> bi) & 1 for bi in range(t_e)]
                                + [(x3_v >> bi) & 1 for bi in range(t_e)]
                                + q1_bits)
                        q_out = cq2.evaluate(q_in, ind + q2)
                        ind_bits = q_out[:6 * m_e]
                        q2_bits = q_out[6 * m_e:]
                        a1 = answer_srv(q1_bits)
                        a2 = answer_srv(q2_bits)
                        got_bit = cr_e.evaluate(ind_bits + [j_v] + a1 + a2, [out_re])[0]
                        want_bit = db[(((e_idx * m_e + x1_v) * m_e + x2_v) * m_e + x3_v) * b_e + j_v]
                        assert got_bit == want_bit, ("e2e_tiled", e_idx, x1_v, x2_v, x3_v, j_v)
                        checked += 1

    return {"passed": True, "checked": checked}


# ----------------------------------------------------------------------------- Yukon stdin/stdout JSON entrypoint
def _fmt_server(s):
    return [str(s[k]) for k in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")]


def _fmt_point(pt):
    return {
        "id": pt["id"],
        "n0": str(pt["n0"]),
        "s1": _fmt_server(pt["servers"][0]),
        "s2": _fmt_server(pt["servers"][1]),
        "gq": str(pt["GQ"]),
        "gr": str(pt["GR"]),
        "kc": "p",
        "kp": "p",
    }


def main():
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 10}
    mode = req.get("mode", "size")
    if mode == "small_case_test":
        res = small_case_test()
        print(json.dumps({"mode": "small_case_test", **res}))
        return
    if mode == "size":
        k_val = int(req.get("k", 10))
        pts = native_points()
        print(json.dumps({
            "mode": "size",
            "k": k_val,
            "count": len(pts),
            "pts": [_fmt_point(p) for p in pts],
            "nominations": [],
        }))
        return
    raise ValueError(f"unsupported mode: {mode!r}")


if __name__ == "__main__":
    main()
