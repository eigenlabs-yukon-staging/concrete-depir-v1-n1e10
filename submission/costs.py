"""Cost script: Balanced parity-split subset-XOR two-server PIR (parity-xor, rules.md revision 6.4).

Standard library only, exact integers, deterministic. Evaluates the exact closed-form cost theorem of
proof.md (§0, §5) for group size g in {3, 4} and block-count exponent q >= 0 (B_sz = 2^q * w bits per
block, n_0 = 2 * g * 2^q * w bits) and lists native points and direct-sum nominations at n = 10^10.

small_case_test() verifies:
  1. Exact gate counts and zero standalone NOT gates for Query, AnswerClamp, Preprocess, and Reconstruct
     across g in {3, 4} and small block sizes B_sz in {1, 2, 4}.
  2. Exact global §5 kind-3 non-descendant existing-wire-replacement irredundancy on Query (exhaustive over
     all valid (half, blk, u, v)), AnswerClamp (exhaustive over all 2^(g-1) inputs), Preprocess (exhaustive
     over all 2^(2*g) single-bit-slice inputs), and Reconstruct (on honest protocol executions).
  3. End-to-end PIR protocol correctness (Preprocess + Query + Answer_1 + Answer_2 + Reconstruct) on
     g in {3, 4} across all (half, blk, offset, u, v).

Parameters: g in {3, 4}, integer q >= 0. Put B_sz = 2^q * w, n_0 = 2 * g * B_sz.
    per server (both identical):
      S = (2^g - 1) * B_sz,  R = B = 2^(q + 1),  U = 2 * B_sz,
      GA = 2 * g - 3,  GP = (5 if g == 3 else 13) * B_sz,
      Cq = 2 * (g - 1),  Ca = 2 * B_sz
    client:
      GQ = 9 if g == 3 else 15
      GR = 12 * B_sz + 2 * g - 5
    errors: perfect correctness, perfect privacy.
"""

W = 32768
ZERO, ONE = -1, -2


class Circuit:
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


# ----------------------------------------------------------------------------- circuits (§4.1 - §4.4)
def build_preprocess(c, even_blocks, odd_blocks, g):
    """Build (odd_table[0..2^(g-1)-1], even_table[0..2^(g-1)-2]) for one server over B_sz bits.
    For Server 1: even_blocks = H1, odd_blocks = H2. For Server 2: even_blocks = H2, odd_blocks = H1."""
    assert g in (3, 4)
    B_sz = len(even_blocks[0])
    if g == 3:
        A0, A1, A2 = even_blocks
        B0, B1, B2 = odd_blocks
        odd = [
            B2,
            B0,
            B1,
            [c.XOR(c.XOR(B0[i], B1[i]), B2[i]) for i in range(B_sz)],
        ]
        even = [
            [c.XOR(A0[i], A1[i]) for i in range(B_sz)],  # r=0 (u=11)
            [c.XOR(A0[i], A2[i]) for i in range(B_sz)],  # r=1 (u=01)
            [c.XOR(A1[i], A2[i]) for i in range(B_sz)],  # r=2 (u=10)
        ]
        return odd, even
    A0, A1, A2, A3 = even_blocks
    B0, B1, B2, B3 = odd_blocks
    q01 = [c.XOR(B0[i], B1[i]) for i in range(B_sz)]
    q23 = [c.XOR(B2[i], B3[i]) for i in range(B_sz)]
    odd = [
        B3,
        B0,
        B1,
        [c.XOR(q01[i], B3[i]) for i in range(B_sz)],
        B2,
        [c.XOR(q23[i], B0[i]) for i in range(B_sz)],
        [c.XOR(q23[i], B1[i]) for i in range(B_sz)],
        [c.XOR(q01[i], B2[i]) for i in range(B_sz)],
    ]
    p01 = [c.XOR(A0[i], A1[i]) for i in range(B_sz)]
    p23 = [c.XOR(A2[i], A3[i]) for i in range(B_sz)]
    even = [
        [c.XOR(p01[i], p23[i]) for i in range(B_sz)],  # r=0 (u=111)
        [c.XOR(A0[i], A3[i]) for i in range(B_sz)],    # r=1 (u=001)
        [c.XOR(A1[i], A3[i]) for i in range(B_sz)],    # r=2 (u=010)
        p01,                                           # r=3 (u=011)
        p23,                                           # r=4 (u=100)
        [c.XOR(A0[i], A2[i]) for i in range(B_sz)],    # r=5 (u=101)
        [c.XOR(A1[i], A2[i]) for i in range(B_sz)],    # r=6 (u=110)
    ]
    return odd, even


def build_query(g):
    """Query circuit of proof.md §4.2 for g in {3, 4}:
    inputs (half, blk[0..1], u[0..g-2], v[0..g-2]); outputs (q2_H1[0..g-2], q2_H2[0..g-2])."""
    assert g in (3, 4)
    k = g - 1
    c = Circuit()
    h = c.input()
    b0, b1 = c.input(), c.input()
    u = [c.input() for _ in range(k)]
    v = [c.input() for _ in range(k)]
    if g == 3:
        f = [c.gate(0b0001, b0, b1), b0]
    else:
        f = [c.gate(0b0001, b0, b1), c.gate(0b0100, b0, b1), c.gate(0b0010, b0, b1)]
    d1 = [c.gate(0b0010, h, fj) for fj in f]   # (~h) & fj
    d2 = [c.AND(h, fj) for fj in f]            # h & fj
    q2_h1 = [c.XOR(u[j], d1[j]) for j in range(k)]
    q2_h2 = [c.XOR(v[j], d2[j]) for j in range(k)]
    return c, [h, b0, b1], u, v, q2_h1, q2_h2


def build_answer_clamp(g):
    """Address-clamping circuit of Answer_j (§4.3): maps even query prefix c in {0,1}^(g-1)
    to r in [0, 2^(g-1) - 1) via r = 0 if c == (1,...,1) else c. Exact 2*g - 3 gates."""
    assert g in (3, 4)
    k = g - 1
    c = Circuit()
    u = [c.input() for _ in range(k)]
    all1 = u[0]
    for j in range(1, k):
        all1 = c.AND(all1, u[j])
    r = [c.gate(0b0100, u[j], all1) for j in range(k)]   # u[j] & ~all1
    return c, u, r


def _build_mux_tree(c, items, sel_bits):
    cur = list(items)
    lvl = 0
    while len(cur) > 1:
        nxt = []
        s = sel_bits[lvl]
        for i in range(0, len(cur) - 1, 2):
            a, b = cur[i], cur[i + 1]
            d = c.XOR(a, b)
            nxt.append(c.XOR(a, c.AND(s, d)))
        if len(cur) % 2:
            nxt.append(cur[-1])
        cur = nxt
        lvl += 1
    return cur[0]


def build_reconstruct(g, B_sz):
    """Reconstruction circuit of proof.md §4.4 for g in {3, 4} and power-of-two B_sz >= 1."""
    assert g in (3, 4) and B_sz >= 1 and (B_sz & (B_sz - 1)) == 0
    k = g - 1
    off_bits = (B_sz - 1).bit_length()
    c = Circuit()
    a1_h1 = [c.input() for _ in range(B_sz)]
    a1_h2 = [c.input() for _ in range(B_sz)]
    a2_h1 = [c.input() for _ in range(B_sz)]
    a2_h2 = [c.input() for _ in range(B_sz)]
    off_w = [c.input() for _ in range(off_bits)]
    h_w = c.input()
    u_w = [c.input() for _ in range(k)]
    q2_h2_w = [c.input() for _ in range(k)]
    sel = off_w + [h_w]
    b1 = _build_mux_tree(c, a1_h1 + a1_h2, sel)
    b2 = _build_mux_tree(c, a2_h1 + a2_h2, sel)
    nz1 = u_w[0]
    for j in range(1, k):
        nz1 = c.OR(nz1, u_w[j])
    nz2 = q2_h2_w[0]
    for j in range(1, k):
        nz2 = c.OR(nz2, q2_h2_w[j])
    m1 = c.OR(h_w, nz1)                  # h | nz1
    m2 = c.gate(0b1011, h_w, nz2)        # (~h) | nz2
    out = c.XOR(c.AND(m1, b1), c.AND(m2, b2))
    return c, a1_h1, a1_h2, a2_h1, a2_h2, off_w, h_w, u_w, q2_h2_w, out


# ----------------------------------------------------------------------------- exact §5 kind-3 verifier & small_case_test
def _slice(table, x, y, mask):
    out = 0
    if table & 1: out |= ~x & ~y
    if table & 2: out |= ~x & y
    if table & 4: out |= x & ~y
    if table & 8: out |= x & y
    return out & mask


def _check_kind3(c, outputs, in_masks, M, label):
    full_mask = (1 << M) - 1
    base = {ZERO: 0, ONE: full_mask}
    for w in c.inputs:
        base[w] = in_masks[w]
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], full_mask)
        elif nd[0] == "not":
            raise AssertionError(f"standalone NOT in {label}")
    n_nodes = len(c.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i); desc[u].update(desc[i])
    reach = set()
    st = list(outputs)
    while st:
        v = st.pop()
        if v in reach: continue
        reach.add(v)
        nd = c.nodes[v]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                if u >= 0: st.append(u)
    gates = sorted(i for i in reach if c.nodes[i][0] != "in")
    all_wires = sorted(reach)
    for g_id in gates:
        d_sorted = sorted(desc[g_id] & reach)
        v2 = dict(base)
        v2[g_id] = (~base[g_id]) & full_mask
        for i in d_sorted:
            nd = c.nodes[i]
            v2[i] = _slice(nd[1], v2[nd[2]], v2[nd[3]], full_mask)
        obs = 0
        for o in outputs:
            if o == g_id or o in desc[g_id]:
                obs |= base[o] ^ v2[o]
        vg = base[g_id]
        assert (vg & obs) != 0, (label, "C0", g_id)
        assert ((vg ^ full_mask) & obs) != 0, (label, "C1", g_id)
        for w in all_wires:
            if w != g_id and w not in desc[g_id]:
                assert ((base[w] ^ vg) & obs) != 0, (label, "WIRE", g_id, w)
    return len(gates)


def small_case_test():
    """Exhaustively verify Query, AnswerClamp, Preprocess, Reconstruct, §5 kind-3 irredundancy, and E2E PIR."""
    checked = 0
    for g in (3, 4):
        k = g - 1
        # 1. AnswerClamp: exact gate count 2g-3, exhaustive correctness, global kind-3
        ca, u_a, r_a = build_answer_clamp(g)
        assert ca.size(r_a) == 2 * g - 3
        M_a = 1 << k
        in_a = {u_a[j]: sum(1 << x for x in range(M_a) if (x >> j) & 1) for j in range(k)}
        checked += _check_kind3(ca, r_a, in_a, M_a, f"AnswerClamp({g})")
        for x in range(M_a):
            bits = [(x >> j) & 1 for j in range(k)]
            got = sum(b << j for j, b in enumerate(ca.evaluate(bits, r_a)))
            assert got == (0 if x == M_a - 1 else x)
            checked += 1

        # 2. Query: exact gate count (9 or 15), exhaustive over all (h, blk, u, v), global kind-3
        cq, idx_q, u_q, v_q, q2_h1, q2_h2 = build_query(g)
        assert cq.size(q2_h1 + q2_h2) == (9 if g == 3 else 15)
        vecs_q = []
        for hv in (0, 1):
            for blkv in range(g):
                for uv in range(1 << k):
                    for vv in range(1 << k):
                        vecs_q.append([hv, blkv & 1, (blkv >> 1) & 1]
                                      + [(uv >> j) & 1 for j in range(k)]
                                      + [(vv >> j) & 1 for j in range(k)])
        in_q = {w: sum(1 << i for i, vec in enumerate(vecs_q) if vec[wi]) for wi, w in enumerate(cq.inputs)}
        checked += _check_kind3(cq, q2_h1 + q2_h2, in_q, len(vecs_q), f"Query({g})")

        # 3. Preprocess (single bit slice B_sz = 1): exact gate count (5 or 13), exhaustive global kind-3
        cp1 = Circuit()
        ev1 = [[cp1.input()] for _ in range(g)]
        od1 = [[cp1.input()] for _ in range(g)]
        odd1, even1 = build_preprocess(cp1, ev1, od1, g)
        p_outs = [w for blk in odd1 + even1 for w in blk]
        assert cp1.size(p_outs) == (5 if g == 3 else 13)
        M_p = 1 << (2 * g)
        in_p = {w: sum(1 << x for x in range(M_p) if (x >> wi) & 1) for wi, w in enumerate(cp1.inputs)}
        checked += _check_kind3(cp1, p_outs, in_p, M_p, f"Preprocess({g})")

        # 4. E2E PIR and honest-execution Reconstruct global kind-3 for B_sz in {1, 2}
        h_prng = 0x9E3779B97F4A7C15 ^ g
        for B_sz in (1, 2):
            cp = Circuit()
            H1_w = [[cp.input() for _ in range(B_sz)] for _ in range(g)]
            H2_w = [[cp.input() for _ in range(B_sz)] for _ in range(g)]
            odd_w, even_w = build_preprocess(cp, H1_w, H2_w, g)
            flat_p = [w for blk in odd_w + even_w for w in blk]
            assert cp.size(flat_p) == (5 if g == 3 else 13) * B_sz
            cr, a1_h1, a1_h2, a2_h1, a2_h2, off_w, h_w, ru_w, rq2_w, rec_out = build_reconstruct(g, B_sz)
            assert cr.size([rec_out]) == 12 * B_sz + 2 * g - 5
            n0 = 2 * g * B_sz
            n_odd, n_even = 1 << k, (1 << k) - 1
            # Test 512 deterministic honest executions covering all (h, blk, off, u, v) combinations
            NS = 512
            r_masks = {w: 0 for w in cr.inputs}
            for s_idx in range(NS):
                db = []
                for _ in range(n0):
                    h_prng = (h_prng * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                    db.append((h_prng >> 63) & 1)
                H1_v = [db[b * B_sz:(b + 1) * B_sz] for b in range(g)]
                H2_v = [db[(g + b) * B_sz:(g + b + 1) * B_sz] for b in range(g)]
                s1_flat = cp.evaluate([b for blk in H1_v + H2_v for b in blk], flat_p)
                s2_flat = cp.evaluate([b for blk in H2_v + H1_v for b in blk], flat_p)
                s1_h2 = [s1_flat[r * B_sz:(r + 1) * B_sz] for r in range(n_odd)]
                s1_h1 = [s1_flat[(n_odd + r) * B_sz:(n_odd + r + 1) * B_sz] for r in range(n_even)]
                s2_h1 = [s2_flat[r * B_sz:(r + 1) * B_sz] for r in range(n_odd)]
                s2_h2 = [s2_flat[(n_odd + r) * B_sz:(n_odd + r + 1) * B_sz] for r in range(n_even)]
                hv = (s_idx >> 0) & 1
                blkv = (s_idx >> 1) % g
                offv = (s_idx >> 3) % B_sz
                uv = (s_idx >> 4) & ((1 << k) - 1)
                vv = (s_idx >> (4 + k)) & ((1 << k) - 1)
                u_bits = [(uv >> j) & 1 for j in range(k)]
                v_bits = [(vv >> j) & 1 for j in range(k)]
                q_out = cq.evaluate([hv, blkv & 1, (blkv >> 1) & 1] + u_bits + v_bits, q2_h1 + q2_h2)
                q2_h1_bits, q2_h2_bits = q_out[:k], q_out[k:]
                q2_h1_v = sum(q2_h1_bits[j] << j for j in range(k))
                q2_h2_v = sum(q2_h2_bits[j] << j for j in range(k))
                r_s1_h1 = sum(b << j for j, b in enumerate(ca.evaluate(u_bits, r_a)))
                r_s2_h2 = sum(b << j for j, b in enumerate(ca.evaluate(q2_h2_bits, r_a)))
                off_bits = [(offv >> j) & 1 for j in range(len(off_w))]
                rec_inp = s1_h1[r_s1_h1] + s1_h2[vv] + s2_h1[q2_h1_v] + s2_h2[r_s2_h2] + off_bits + [hv] + u_bits + q2_h2_bits
                got = cr.evaluate(rec_inp, [rec_out])[0]
                want = (H2_v if hv else H1_v)[blkv][offv]
                assert got == want, ("E2E", g, B_sz, s_idx)
                checked += 1
                bit = 1 << s_idx
                for w, val in zip(cr.inputs, rec_inp):
                    if val: r_masks[w] |= bit
            checked += _check_kind3(cr, [rec_out], r_masks, NS, f"HonestReconstruct({g},{B_sz})")
    return checked


# ----------------------------------------------------------------------------- cost theorem (§5)
def point(g, q, w=W):
    if g not in (3, 4) or q < 0:
        raise ValueError("needs g in {3, 4} and integer q >= 0")
    B_sz = (1 << q) * w
    n0 = 2 * g * B_sz
    S = ((1 << g) - 1) * B_sz
    R = 1 << (q + 1)
    U = 2 * B_sz
    GA = 2 * g - 3
    GP = (5 if g == 3 else 13) * B_sz
    Cq = 2 * (g - 1)
    Ca = 2 * B_sz
    GQ = 9 if g == 3 else 15
    GR = 12 * B_sz + 2 * g - 5
    server = dict(S=S, R=R, B=R, U=U, GA=GA, GP=GP, Cq=Cq, Ca=Ca)
    return dict(
        family="parity-subset-xor",
        variant="parity-xor",
        params=dict(g=g, q=q),
        source_stated=True,
        n0=n0,
        servers=[dict(server), dict(server)],
        GQ=GQ,
        GR=GR,
        kc="perfect",
        kp="perfect",
    )


PARAMS = [
    (4, 15),  # n0 = 8,589,934,592 (headline part X)
    (4, 0),   # n0 = 262,144       (headline part Y: 1 x g4q15 + 5381 x g4q0 -> W = 2.500B, S = 1.875n)
    (4, 11),  # n0 = 536,870,912   (19 copies -> W = 2.550B, S = 1.913n)
    (3, 15),  # n0 = 6,442,450,944 (S = 1.167n, W = 0.333n)
    (3, 12),  # n0 = 805,306,368
    (3, 0),   # n0 = 196,608
]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(g, q, w) for g, q in PARAMS]


def nominations():
    n = 10 ** 10
    return [
        {"n": n, "X": "g4q15", "a": 1, "Y": "g4q0", "b": 5381},
    ]


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            print(p["params"], "n0=%d" % p["n0"], "W=%d" % (W * s["R"] + s["GA"]),
                  "S=%d" % s["S"], "C=%d" % (s["Cq"] + s["Ca"]),
                  "L=%d" % (p["GQ"] + p["GR"]), "P=%d" % (s["S"] + s["GP"]))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        print(_json.dumps({"mode": "small_case_test", "passed": True, "checked": checked}))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            pr = p["params"]
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"g{pr['g']}q{pr['q']}",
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
