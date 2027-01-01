"""Cost script: two-server PIR with two-level one-hot (Klein-Paterson style) client selection (rules.md rev 6.4).

Standard library only, exact integers, deterministic.

Theorem (proof.md section 0).  The theorems are stated for the rules' block size w = 32768 (beta = 15).  The circuit
builders take beta as a parameter only so that small_case_test() can run the same code at small block sizes
(beta <= 6, outside the theorem's range, as rules section 8 item 5 allows).

Family A (triangle + tail):  integers T >= 1, 0 <= R <= w/2, even k >= 128.   n0 = 3 w T + 2 R.
    S_1 = S_2 = 3 w T + R,  R_j = B_j = T + [R >= 1],  U_j = w T + R,  G_A,j = 0,
    G_P,1 = 3 w T,  G_P,2 = 0,  C_q,j = 2,  C_a,j = w T + R,
    G_Q = D(n0, 3w) + 4k + 7         (D = the reference divider count of rules.md section 5)
    G_R = Dec(beta) + 4 w T + [R >= 1] (4 R - 1) + 3 (J - 1),  J = T + [R >= 1]
    eps_c = 0 (perfect),  eps_p = 2^-k  (kp = k).

Family B (split):  integer R >= w.   n0 = 2 R.
    S_j = R,  R_j = B_j = ceil(R / w),  U_j = R,  G_A,j = G_P,j = 0,  C_q,j = 0,  C_a,j = R,
    G_Q = 0,  G_R = Dec(beta) + 2 n0 + 2 G - 3,  G = ceil(n0 / w),
    eps_c = eps_p = 0 (perfect).

Family C (parity-4 subset XOR):  integer M >= 1.   n0 = 8 M w.
    S_j = 15 M w,  R_j = B_j = 2 M,  U_j = C_a,j = 2 M w,  G_A,j = 5,  G_P,j = 13 M w,  C_q,j = 6,
    G_Q = D(n0, M w) + 15,  G_R = Dec(beta) + 8 M w + 3 (2 M - 1) + 4,
    eps_c = eps_p = 0 (perfect).

Dec(1) = 0, Dec(b) = 2^b + Dec(ceil(b/2)) + Dec(floor(b/2)) for b >= 2 (one-hot decoder; Dec(15) = 33236).

All counts are closed forms (G_Q contains the reference divider count D); build_client_A / _B / _C construct exactly
the circuits of proof.md sections 2-5C for any beta, and small_case_test() checks (a) the closed forms against the built circuits, (b) end-to-end correctness of
the whole protocol on every index and coin string and every database (Families A, B: all 2^n0 databases; Family C:
the affine spanning set {0, e_0, ..., e_(n0-1)}, which suffices because every wire is affine in x for fixed index
and coins, proof.md section 7), and (c) single-gate output-level irredundancy
({0, 1, a, ~a, b, ~b}, plus absorbable NOTs) of every non-reference gate, over all valid executions, at small beta.
"""
from math import comb  # noqa: F401  (kept for parity with other cost scripts)

BETA = 15
W = 1 << BETA

# ----------------------------------------------------------------------------- gate-level builder
# Identical to the challenge's reference builder (checkers/reference_circuits.py, checker 6.3-fix9): any function of
# at most two input bits costs 1; wires, fan-out and constants are free; constants folded, identical gates merged.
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
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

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
        return sum(1 for v in self.reach(outputs) if self.nodes[v][0] != "in")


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


def build_client_B(R, beta=BETA):
    """Family B client: no query; reconstruct selects bit i from A1 || A2 by the two-level selection."""
    w = 1 << beta
    assert R >= w
    n0 = 2 * R
    ell = index_width(n0)
    c = Circuit()
    ib = [c.input() for _ in range(ell)]
    A1 = [c.input() for _ in range(R)]
    A2 = [c.input() for _ in range(R)]
    data = A1 + A2                                        # data[p] = x_p
    lo = build_onehot(c, ib[:beta])
    G = -(-n0 // w)
    groups = []
    for g in range(G):
        terms = [AND_L(c, lo[cc], (data[g * w + cc], 0)) for cc in range(w) if g * w + cc < n0]
        groups.append([xor_chain(c, terms)])
    hi_bits = ib[beta:beta + max(0, (G - 1).bit_length())]
    y = build_mux_tree(c, groups, hi_bits)[0]
    return dict(c=c, ib=ib, A1=A1, A2=A2, y=y, n0=n0, ell=ell, w=w, G=G, beta=beta, query_outs=[], state=[])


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


def GR_B(R, beta=BETA):
    w = 1 << beta
    n0 = 2 * R
    G = -(-n0 // w)
    return dec_count(beta) + 2 * n0 + 2 * G - 3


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


def point_B(R, beta=BETA):
    w = 1 << beta
    if not R >= w:
        raise ValueError("Family B needs R >= w")
    n0 = 2 * R
    nr = -(-R // w)
    s = dict(S=R, R=nr, B=nr, U=R, GA=0, GP=0, Cq=0, Ca=R)
    return dict(id="splitKP_R%d" % R, family="split-kp", params=dict(R=R, w=w), n0=n0,
                servers=[dict(s), dict(s)], GQ=0, GR=GR_B(R, beta), kc="perfect", kp="perfect")


# ----------------------------------------------------------------------------- Family C (par4-kp)
# Parity-split subset-XOR scheme with g = 4 blocks per half (rows interleaved), two-level one-hot selection.
def _odd4(cv):
    """odd(c) for c in [8]: the weight-odd vector (c0, c1, c2, 1 ^ c0 ^ c1 ^ c2) as a 4-bit mask (bit s = part s)."""
    c0, c1, c2 = cv & 1, (cv >> 1) & 1, (cv >> 2) & 1
    return cv | ((1 ^ c0 ^ c1 ^ c2) << 3)


def _even4(cv):
    c0, c1, c2 = cv & 1, (cv >> 1) & 1, (cv >> 2) & 1
    return cv | ((c0 ^ c1 ^ c2) << 3)


EVEN_SLOTS = [7, 1, 2, 3, 4, 5, 6]      # region-1 slot r stores even(EVEN_SLOTS[r]); slot 0 holds u = 111


def build_query_C(c, ib, z, M, beta):
    """Family C query (proof.md section 5C, Query).  Returns (q1 wires, q2 wires, state dict)."""
    w = 1 << beta
    qd, rd = divmod_constant(c, ib, M * w)              # reference D: floor(i / (M w)), i mod (M w)
    half, b0, b1 = qd[0], qd[1], qd[2]                  # i = off + M w (half + 2 blk), blk = b0 + 2 b1 < 4
    u, v = z[0:3], z[3:6]
    e = [c.gate(0b0001, b0, b1), c.gate(0b0100, b0, b1), c.gate(0b0010, b0, b1)]   # flip(blk) = e_blk, 0 if blk = 3
    x0 = [c.gate(0b0010, half, e[t]) for t in range(3)]    # NOT half AND e_t
    x1 = [c.AND(half, e[t]) for t in range(3)]             # half AND e_t
    q2h0 = [c.XOR(u[t], x0[t]) for t in range(3)]
    q2h1 = [c.XOR(v[t], x1[t]) for t in range(3)]
    q1 = list(u) + list(v)
    q2 = q2h0 + q2h1
    rho_bits = rd[beta:beta + max(0, (M - 1).bit_length())]   # row inside the block: (i mod Mw) >> beta
    return q1, q2, dict(half=half, rho=rho_bits, u=u, q2h1=q2h1)


def query_count_C(M, beta=BETA):
    w = 1 << beta
    n0 = 8 * M * w
    c = Circuit()
    ib = [c.input() for _ in range(index_width(n0))]
    z = [c.input() for _ in range(6)]
    q1, q2, st = build_query_C(c, ib, z, M, beta)
    return c.size(q1 + q2 + [st["half"]] + list(st["rho"]))


def build_client_C(M, beta=BETA):
    w = 1 << beta
    assert M >= 1
    n0 = 8 * M * w
    ell = index_width(n0)
    c = Circuit()
    ib = [c.input() for _ in range(ell)]
    z = [c.input() for _ in range(6)]
    q1, q2, st = build_query_C(c, ib, z, M, beta)
    # answers: server j sends [H0 part: M blocks] || [H1 part: M blocks]
    A1 = [[[c.input() for _ in range(w)] for _ in range(M)] for _ in range(2)]   # A1[h][row][col]
    A2 = [[[c.input() for _ in range(w)] for _ in range(M)] for _ in range(2)]
    lo = build_onehot(c, ib[:beta])
    nz1 = c.OR(c.OR(st["u"][0], st["u"][1]), st["u"][2])            # [u != 0]
    q = st["q2h1"]
    nz2 = c.OR(c.OR(q[0], q[1]), q[2])                              # [q2,H1 != 0]
    groups = []
    for rho in range(M):
        for h in (0, 1):
            s1 = xor_chain(c, [AND_L(c, lo[cc], (A1[h][rho][cc], 0)) for cc in range(w)])
            s2 = xor_chain(c, [AND_L(c, lo[cc], (A2[h][rho][cc], 0)) for cc in range(w)])
            if h == 0:
                t = c.XOR(s2, c.AND(nz1, s1))          # half 0: server 2 (odd, H0) always, server 1 (even, H0) iff u != 0
            else:
                t = c.XOR(s1, c.AND(nz2, s2))          # half 1: server 1 (odd, H1) always, server 2 (even, H1) iff q2,H1 != 0
            groups.append([t])                         # group index 2 rho + h
    sel = [st["half"]] + list(st["rho"])
    y = build_mux_tree(c, groups, sel)[0]
    return dict(c=c, ib=ib, z=z, A1=A1, A2=A2, query_outs=q2, q1=q1, state=[st["half"]] + list(st["rho"]),
                y=y, n0=n0, ell=ell, w=w, M=M, beta=beta)


def GQ_C(M, beta=BETA):
    """G_Q = D(n0, M w) + 15."""
    w = 1 << beta
    return D_ref(8 * M * w, M * w) + 15


def GR_C(M, beta=BETA):
    """G_R = Dec(beta) + 8 M w + 3 (2M - 1) + 4."""
    w = 1 << beta
    return dec_count(beta) + 8 * M * w + 3 * (2 * M - 1) + 4


def point_C(M, beta=BETA):
    w = 1 << beta
    if not M >= 1:
        raise ValueError("Family C needs M >= 1")
    n0 = 8 * M * w
    s = dict(S=15 * M * w, R=2 * M, B=2 * M, U=2 * M * w, GA=5, GP=13 * M * w, Cq=6, Ca=2 * M * w)
    return dict(id="par4KP_M%d" % M, family="par4-kp", params=dict(M=M, w=w), n0=n0,
                servers=[dict(s), dict(s)], GQ=GQ_C(M, beta), GR=GR_C(M, beta), kc="perfect", kp="perfect")


def _executions_C(M, beta, all_databases=False, indices=None):
    """All executions with database in the affine-spanning set {0, e_0, ..., e_{n0-1}} (or, with all_databases=True,
    in all of {0,1}^n0), every index (or every index in `indices`), every coin string.

    Execution e = ((i * 64 + zv) * (n0 + 1) + d); database d = 0 is all-zero, d = p + 1 is the unit vector e_p.
    For fixed (i, coins) every client output, and every wire of the circuit, is an affine function of x (section 7),
    so agreement on this set implies agreement on all 2^n0 databases."""
    cl = build_client_C(M, beta)
    c, w, n0 = cl["c"], cl["w"], cl["n0"]
    if all_databases:
        X = 1 << n0
        unit = _xpat(n0)                               # column of database bit p over all 2^n0 databases
    else:
        X = n0 + 1
        unit = [1 << (p + 1) for p in range(n0)]       # column of database bit p over the X databases
    full = (1 << X) - 1
    blocks = [(i, zv) for i in (range(n0) if indices is None else indices) for zv in range(64)]
    N = len(blocks) * X
    mask = (1 << N) - 1

    def column(fn):
        col = 0
        for e, (i, zv) in enumerate(blocks):
            vv = fn(i, zv)
            if vv:
                col |= vv << (e * X)
        return col

    cols = {}
    for b, wire in enumerate(cl["ib"]):
        cols[wire] = column(lambda i, zv, b=b: full if (i >> b) & 1 else 0)
    for b, wire in enumerate(cl["z"]):
        cols[wire] = column(lambda i, zv, b=b: full if (zv >> b) & 1 else 0)
    B = M * w

    def dbit(h, s, row, cc):          # column of database bit (half h, part s, row, col)
        return unit[cc + row * w + B * (h + 2 * s)]

    def subset(h, smask, row, cc):
        acc = 0
        for s in range(4):
            if (smask >> s) & 1:
                acc ^= dbit(h, s, row, cc)
        return acc

    def clamp(uv):
        return 0 if uv == 7 else uv

    # Server 1: region 0 block 8 t + v = odd(v) subset of H1 row t; region 1 block 8M + 7 t + r = even(EVEN_SLOTS[r])
    #           subset of H0 row t.  Server 2: the mirror (region 0: odd of H0, region 1: even of H1).
    def s1_block(blk, cc):
        if blk < 8 * M:
            t, vv = divmod(blk, 8)
            return subset(1, _odd4(vv), t, cc)
        t, r = divmod(blk - 8 * M, 7)
        return subset(0, _even4(EVEN_SLOTS[r]), t, cc)

    def s2_block(blk, cc):
        if blk < 8 * M:
            t, vv = divmod(blk, 8)
            return subset(0, _odd4(vv), t, cc)
        t, r = divmod(blk - 8 * M, 7)
        return subset(1, _even4(EVEN_SLOTS[r]), t, cc)

    def flip(blk):
        return (1 << blk) if blk < 3 else 0

    def queries(i, zv):
        off, qd = i % B, i // B
        h, blk = qd & 1, qd >> 1
        u, vv = zv & 7, zv >> 3
        return u, vv, u ^ (flip(blk) if h == 0 else 0), vv ^ (flip(blk) if h == 1 else 0)

    Q = {bz: queries(*bz) for bz in blocks}
    for t in range(M):
        for cc in range(w):
            # server 1 answer: H0 part = region-1 read at clamp(u); H1 part = region-0 read at v
            cols[cl["A1"][0][t][cc]] = column(lambda i, zv, t=t, cc=cc: s1_block(8 * M + 7 * t + clamp(Q[(i, zv)][0]), cc))
            cols[cl["A1"][1][t][cc]] = column(lambda i, zv, t=t, cc=cc: s1_block(8 * t + Q[(i, zv)][1], cc))
            # server 2 answer: H0 part = region-0 read at q2,H0; H1 part = region-1 read at clamp(q2,H1)
            cols[cl["A2"][0][t][cc]] = column(lambda i, zv, t=t, cc=cc: s2_block(8 * t + Q[(i, zv)][2], cc))
            cols[cl["A2"][1][t][cc]] = column(lambda i, zv, t=t, cc=cc: s2_block(8 * M + 7 * t + clamp(Q[(i, zv)][3]), cc))
    expect = column(lambda i, zv: unit[i])
    want_q = []
    for idx in range(3):
        want_q.append(column(lambda i, zv, idx=idx: full if (Q[(i, zv)][2] >> idx) & 1 else 0))
    for idx in range(3):
        want_q.append(column(lambda i, zv, idx=idx: full if (Q[(i, zv)][3] >> idx) & 1 else 0))
    return cl, cols, mask, expect, N, want_q


def _server_answer_gates_C():
    """The Family C answer clamp (proof.md section 5C, Answers): r = 0 if u = 111 else u.  Returns (gate count, table ok)."""
    c = Circuit()
    u = [c.input() for _ in range(3)]
    all1 = c.AND(c.AND(u[0], u[1]), u[2])
    r = [c.gate(0b0100, u[t], all1) for t in range(3)]
    ok = True
    for uv in range(8):
        val = _eval(c, {u[t]: (uv >> t) & 1 for t in range(3)}, 1)
        rv = sum(val[r[t]] << t for t in range(3))
        ok &= rv == (0 if uv == 7 else uv) and rv < 7
    return c.size(r), ok


def _preprocess_gates_C():
    """Per-row-position XOR gates of one server's preprocessing (proof.md section 5C, Preprocessing): 6 (odd) + 7 (even) = 13."""
    c = Circuit()
    a = [c.input() for _ in range(4)]          # four parts of one half (odd table)
    p01, p23 = c.XOR(a[0], a[1]), c.XOR(a[2], a[3])
    odd = [a[0], a[1], a[2], a[3], c.XOR(p01, a[2]), c.XOR(p01, a[3]), c.XOR(p23, a[0]), c.XOR(p23, a[1])]
    b = [c.input() for _ in range(4)]          # four parts of the other half (even table)
    pairs = [c.XOR(b[s], b[t]) for s in range(4) for t in range(s + 1, 4)]
    allb = c.XOR(pairs[0], pairs[5])           # (b0 ^ b1) ^ (b2 ^ b3)
    even = pairs + [allb]
    # check functions
    ok = True
    for xv in range(256):
        val = _eval(c, {**{a[s]: (xv >> s) & 1 for s in range(4)}, **{b[s]: (xv >> (4 + s)) & 1 for s in range(4)}}, 1)
        xa, xb = xv & 15, xv >> 4
        par = lambda x, m: bin(x & m).count("1") & 1
        ok &= [val[o] for o in odd] == [par(xa, m) for m in (1, 2, 4, 8, 7, 11, 13, 14)]
        ok &= [val[o] for o in even] == [par(xb, m) for m in (3, 5, 9, 6, 10, 12, 15)]
    return c.size(odd + even), ok


# Listed native points at n = 10^10 (both pad to n exactly: n0 = n).
POINTS_A = [(101725, 12800, 128)]       # n0 = 3 * 32768 * 101725 + 2 * 12800 = 10^10
POINTS_B = [5 * 10 ** 9]                # n0 = 10^10
POINTS_C = [38147]                      # n0 = 8 * 38147 * 32768 = 10,000,007,168 >= 10^10


def native_points(grid_sizes=None, cap=None, w=W):
    return ([point_A(T, R, k) for (T, R, k) in POINTS_A] + [point_B(R) for R in POINTS_B]
            + [point_C(M) for M in POINTS_C])


def scores(p):
    s1, s2 = p["servers"]
    return dict(W=max(W * s["R"] + s["GA"] for s in (s1, s2)), S=max(s1["S"], s2["S"]),
                C=max(s["Cq"] + s["Ca"] for s in (s1, s2)), L=p["GQ"] + p["GR"],
                P=max(s["S"] + s["GP"] for s in (s1, s2)))


# ----------------------------------------------------------------------------- simulation of the whole protocol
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


def _executions_B(R, beta):
    cl = build_client_B(R, beta)
    n0 = cl["n0"]
    X = 1 << n0
    full = (1 << X) - 1
    xp = _xpat(n0)
    N = n0 * X
    mask = (1 << N) - 1

    def column(fn):
        col = 0
        for i in range(n0):
            v = fn(i)
            if v:
                col |= v << (i * X)
        return col

    cols = {}
    for b, wire in enumerate(cl["ib"]):
        cols[wire] = column(lambda i, b=b: full if (i >> b) & 1 else 0)
    for p in range(R):      # server 1 sends x[0, R), server 2 sends x[R, 2R)
        cols[cl["A1"][p]] = column(lambda i, p=p: xp[p])
        cols[cl["A2"][p]] = column(lambda i, p=p: xp[R + p])
    expect = column(lambda i: xp[i])
    return cl, cols, mask, expect, N, []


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
            findings.append((g, "constant", int(base[g] == mask)))
        for pol, target in (("eq", base[g]), ("neg", ~base[g] & mask)):
            for u in by_val.get(target, ()):
                if u != g and u not in desc:
                    findings.append((g, u, pol))
    return findings


# Small cases: (T, R, k, beta).  They run the same builders as the listed points and, between them, exercise every
# branch those builders take at the listed points: one-hot decoders with b = 1 (literal pair) and b >= 2 (recursive),
# rows T >= 1 with and without a tail group (R = 0 / R >= 1), mux trees with J = 1, 2 (pair) and odd J (carried
# item), the reference D instance on ell-bit indices with restricted range, coin trees with k/2 = 1, 2, 3 leaves.
SMALL_A = [(1, 0, 2, 1), (1, 1, 2, 1), (2, 0, 2, 1), (2, 1, 2, 1), (1, 1, 4, 1), (1, 0, 6, 1), (1, 1, 2, 2),
           (1, 2, 2, 2)]
SMALL_B = [(2, 1), (3, 1), (4, 2), (5, 2), (8, 3), (9, 3)]
COUNT_A = [(T, R, k, beta) for beta in (1, 2, 3, 4, 5) for T in (1, 2, 3, 5, 8) for R in sorted({0, 1, (1 << beta) // 2})
           for k in (2, 4, 6)]
SMALL_C = [(1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (1, 2), (3, 2), (1, 3)]
COUNT_C = [(M, beta) for beta in (1, 2, 3, 4, 5, 6) for M in (1, 2, 3, 4, 5, 7, 12, 13)]
COUNT_B = [(R, beta) for beta in (1, 2, 3, 4, 5, 6) for R in ((1 << beta), (1 << beta) + 1, 3 << beta, 5 * (1 << beta) + 3)]


def small_case_test(verbose=False):
    checked = 0
    # (a) closed forms against the built circuits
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
    for (R, beta) in COUNT_B:
        cl = build_client_B(R, beta)
        gq, gr = client_counts(cl)
        assert gq == 0 and gr == GR_B(R, beta), ("GR_B", R, beta, gr, GR_B(R, beta))
        checked += 1
    assert dec_count(BETA) == 33236
    for (M, beta) in COUNT_C:
        cl = build_client_C(M, beta)
        gq, gr = client_counts(cl)
        assert gq == GQ_C(M, beta) and gr == GR_C(M, beta), ("C counts", M, beta, gq, gr)
        assert query_count_C(M, beta) == GQ_C(M, beta)
        checked += 1
    for M in POINTS_C:                               # the listed point's query circuit, built at full size
        assert query_count_C(M) == GQ_C(M), ("GQ_C listed", M)
        checked += 1
    ga, ok_ga = _server_answer_gates_C()
    gp, ok_gp = _preprocess_gates_C()
    assert ga == 5 and ok_ga and gp == 13 and ok_gp
    for (T, R, k) in POINTS_A:                       # the listed points' query circuits, built at full size
        assert query_count_A(T, R, k) == GQ_A(T, R, k), ("GQ listed", T, R, k)
        checked += 1
    # (b) end-to-end correctness on every database, index and coin string, and (c) the ODC scan
    for (T, R, k, beta) in SMALL_A:
        cl, cols, mask, expect, N, want_q = _executions_A(T, R, k, beta)
        val = _eval(cl["c"], cols, mask)
        assert val[cl["y"]] == expect, ("correctness A", T, R, k, beta)
        assert [val[o] for o in cl["query_outs"]] == want_q, ("query A", T, R, k, beta)
        checked += N
        exempt = divider_nodes(cl, 3 * cl["w"])
        # the reference M instance (mux tree) is scanned too, i.e. NOT exempted: it must also be clean
        findings, ng = odc_scan(cl, cols, mask, exempt)
        assert not findings, ("odc A", T, R, k, beta, findings[:5])
        ident = wire_identity_scan(cl, cols, mask, exempt)
        assert not ident, ("identity A", T, R, k, beta, ident[:5])
        checked += ng
    for (R, beta) in SMALL_B:
        cl, cols, mask, expect, N, _ = _executions_B(R, beta)
        val = _eval(cl["c"], cols, mask)
        assert val[cl["y"]] == expect, ("correctness B", R, beta)
        checked += N
        findings, ng = odc_scan(cl, cols, mask, set())
        assert not findings, ("odc B", R, beta, findings[:5])
        ident = wire_identity_scan(cl, cols, mask, set())
        assert not ident, ("identity B", R, beta, ident[:5])
        checked += ng
    for (M, beta) in SMALL_C:
        cl, cols, mask, expect, N, want_q = _executions_C(M, beta)
        val = _eval(cl["c"], cols, mask)
        assert val[cl["y"]] == expect, ("correctness C", M, beta)
        assert [val[o] for o in cl["query_outs"]] == want_q, ("query C", M, beta)
        checked += N
        exc = divider_nodes(cl, M * cl["w"])
        findings, ng = odc_scan(cl, cols, mask, exc)
        assert not findings, ("odc C", M, beta, findings[:5])
        ident = wire_identity_scan(cl, cols, mask, exc)
        assert not ident, ("identity C", M, beta, ident[:5])
        checked += ng
    checked += small_case_test_c_full()
    # (d) privacy distribution of the queries: exact counts over all 2^k coin strings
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


def small_case_test_c_full():
    """Family C at (M, beta) = (1, 1): every database in {0,1}^16, every index, every coin string (2^16 * 16 * 64
    executions): correctness, query wires, the ODC scan and the wire-identity scan.  To bound memory the executions
    are processed in 8 chunks of 2 indices each (the circuit, hence every node id, is identical in every chunk); a scan
    finding must hold on every execution, so the reported findings are the intersection over the chunks."""
    total = 0
    odc_f = ident_f = None
    n0 = 16
    for lo in range(0, n0, 2):
        cl, cols, mask, expect, N, want_q = _executions_C(1, 1, all_databases=True, indices=range(lo, lo + 2))
        val = _eval(cl["c"], cols, mask)
        assert val[cl["y"]] == expect, ("correctness C full", lo)
        assert [val[o] for o in cl["query_outs"]] == want_q, ("query C full", lo)
        del val
        exc = divider_nodes(cl, cl["w"])
        findings, ng = odc_scan(cl, cols, mask, exc)
        odc_f = set(findings) if odc_f is None else odc_f & set(findings)
        ident = wire_identity_scan(cl, cols, mask, exc)
        ident_f = set(ident) if ident_f is None else ident_f & set(ident)
        total += N
        del cols, expect, want_q
    assert not odc_f, ("odc C full", list(odc_f)[:5])
    assert not ident_f, ("identity C full", list(ident_f)[:5])
    return total + ng


# --- Yukon llm-verifier Docker initial_runs entrypoint (stdin JSON -> stdout JSON) ---
def _fmt(p):
    s1, s2 = p["servers"]
    return {
        "id": p["id"],
        "n0": str(p["n0"]),
        "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
        "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
        "gq": str(p["GQ"]), "gr": str(p["GR"]),
        "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
        "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
    }


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            print(p["id"], "n0=%d" % p["n0"], scores(p))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        print(_json.dumps({"mode": "small_case_test", "passed": True, "checked": checked}))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = [_fmt(p) for p in pts]
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out,
                           "scores": {p["id"]: {a: str(v) for a, v in scores(p).items()} for p in pts}}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
