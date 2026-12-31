"""Cost script: K_3 triangle pair-singleton two-server PIR (tri-xor, rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates the exact closed-form cost theorem of
proof.md (§0, §5) for:
  - Theorem 1 (`tri-xor`): for every integer q >= 0 (B = 2^q * w, w = 32768, n0 = 3 * B) and every even
    integer k >= 128 (coin count for r = R mod 3, exact statistical privacy error eps_p = 2^-k, kp = k,
    perfect correctness kc = "perfect"):
      Server 1: S1 = 3*B, R1 = B1 = 2^q, U1 = B, GA1 = 0, GP1 = 3*B, Cq1 = 2, Ca1 = B
      Server 2: S2 = 3*B, R2 = B2 = 2^q, U2 = B, GA2 = 0, GP2 = 0,   Cq2 = 2, Ca2 = B
      Client:   GQ = 5*k + 9,  GR = 5*B - 3
  - Proposition 2 (`split-db`): for every integer n0 >= 2 (S1 = ceil(n0/2), S2 = floor(n0/2),
    R_j = B_j = ceil(S_j/w), U_j = Ca_j = S_j, GA_j = GP_j = Cq_j = GQ = 0, GR = 3*(n0 - 1),
    kc = kp = "perfect").

Headline candidate at n = 10^10: direct sum 101,725 x tri_q0_k128 + 1 x split_25600, achieving
  W = 3,333,357,568,  S = 9,999,987,200 (<= 1.0n),  C = 3,333,337,602,  L = 16,666,701,848,  P = 19,999,961,600.
"""

import json
import sys

W = 32768
ZERO, ONE = -1, -2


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
        """4-bit truth table: bit (2*x + y) is f(x, y)."""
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
    def ANDN(self, a, b): return self.gate(0b0100, a, b)   # a AND (NOT b)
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


# ----------------------------------------------------------------------------- circuits of proof.md §4
def add_mod3(c, x, y):
    """Exact 8-gate mod-3 trit adder on valid 2-bit encodings {(0,0)=0, (1,0)=1, (0,1)=2} (§4.2)."""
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
    """Query circuit of proof.md §4.2 for even k >= 2 (exact 5*k + 9 gates, zero standalone NOTs).
    Inputs: target part t = (t0, t1) in {(0,0),(1,0),(0,1)} and k uniform coins z_0..z_{k-1}.
    Outputs: q1 = (t - r) mod 3, q2 = (t + r) mod 3, use_a1 = [r != 0], where r = R mod 3."""
    assert k >= 2 and k % 2 == 0
    c = Circuit()
    t0, t1 = c.input(), c.input()
    zs = [c.input() for _ in range(k)]
    cur = [(c.ANDN(zs[2 * j], zs[2 * j + 1]), c.ANDN(zs[2 * j + 1], zs[2 * j])) for j in range(k // 2)]
    while len(cur) > 1:
        nxt = []
        for j in range(0, len(cur), 2):
            if j + 1 < len(cur):
                nxt.append(add_mod3(c, cur[j], cur[j + 1]))
            else:
                nxt.append(cur[j])
        cur = nxt
    r0, r1 = cur[0]
    q1 = add_mod3(c, (t0, t1), (r1, r0))   # -r mod 3 swaps (r0, r1) -> (r1, r0)
    q2 = add_mod3(c, (t0, t1), (r0, r1))   # +r mod 3
    use_a1 = c.OR(r0, r1)
    return c, (t0, t1), zs, q1, q2, use_a1


def build_mux_tree(c, items, sel_wires):
    """Standard binary multiplexer tree M(len(items), 1) using exact 3*(len(items) - 1) gates."""
    cur = list(items)
    lvl = 0
    while len(cur) > 1:
        s = sel_wires[lvl]
        nxt = []
        for j in range(0, len(cur), 2):
            if j + 1 < len(cur):
                nxt.append(c.MUX(s, cur[j], cur[j + 1]))
            else:
                nxt.append(cur[j])
        cur = nxt
        lvl += 1
    return cur[0]


def build_tri_reconstruct(B_len):
    """Reconstruct circuit of proof.md §4.4 for power-of-two part size B_len = 2^s (exact 5*B_len - 3 gates)."""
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


# ----------------------------------------------------------------------------- native points & nominations
def tri_point(q, k):
    """Native point of Theorem 1 for integer q >= 0 (B = 2^q * w) and even integer k >= 128."""
    assert q >= 0 and k >= 128 and k % 2 == 0
    M = 1 << q
    B = M * W
    n0 = 3 * B
    s1 = {"S": n0, "R": M, "B": M, "U": B, "GA": 0, "GP": n0, "Cq": 2, "Ca": B}
    s2 = {"S": n0, "R": M, "B": M, "U": B, "GA": 0, "GP": 0,  "Cq": 2, "Ca": B}
    return {
        "family": "triangle-pair-singleton",
        "variant": "tri-xor",
        "id": f"tri_q{q}_k{k}",
        "params": {"q": q, "k": k},
        "source_stated": True,
        "n0": n0,
        "servers": [s1, s2],
        "GQ": 5 * k + 9,
        "GR": 5 * B - 3,
        "kc": "perfect",
        "kp": k,
    }


def split_db_point(n0):
    """Native point of Proposition 2 (split-db) for integer n0 >= 2."""
    assert n0 >= 2
    s1_bits = (n0 + 1) // 2
    s2_bits = n0 // 2
    r1 = (s1_bits + W - 1) // W
    r2 = (s2_bits + W - 1) // W
    return {
        "family": "split-db",
        "variant": "split-db-half-storage",
        "id": f"split_{n0}",
        "params": {"n0": n0},
        "source_stated": True,
        "n0": n0,
        "servers": [
            {"S": s1_bits, "R": r1, "B": r1, "U": s1_bits, "GA": 0, "GP": 0, "Cq": 0, "Ca": s1_bits},
            {"S": s2_bits, "R": r2, "B": r2, "U": s2_bits, "GA": 0, "GP": 0, "Cq": 0, "Ca": s2_bits},
        ],
        "GQ": 0,
        "GR": 3 * (n0 - 1),
        "kc": "perfect",
        "kp": "perfect",
    }


def native_points():
    return [
        tri_point(0, 128),
        tri_point(1, 128),
        tri_point(10, 128),
        split_db_point(25600),
    ]


def nominated_direct_sums():
    return [
        {"n": 10 ** 10, "X": "tri_q0_k128", "a": 101725, "Y": "split_25600", "b": 1},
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
    """Exact global §5 kind-3 check: verify zero gates can be replaced by {0, 1} or any non-descendant wire/negation."""
    M = len(valid_vecs)
    full = (1 << M) - 1
    base = {}
    for bi, w in enumerate(inputs):
        base[w] = sum(1 << vi for vi, vec in enumerate(valid_vecs) if vec[bi])
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], full)
        elif nd[0] == "not":
            raise AssertionError("unexpected standalone NOT gate")
    n_nodes = len(c.nodes)
    desc = [set() for _ in range(n_nodes)]
    for i in range(n_nodes - 1, -1, -1):
        nd = c.nodes[i]
        if nd[0] == "g":
            for u in (nd[2], nd[3]):
                desc[u].add(i)
                desc[u].update(desc[i])
    gates = [i for i, nd in enumerate(c.nodes) if nd[0] != "in"]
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
        for w in range(n_nodes):
            if w != g and w not in desc[g]:
                assert ((base[w] ^ vg) & obs) != 0, ("wire_rep", g, w)
                assert (((base[w] ^ full) ^ vg) & obs) != 0, ("neg_wire_rep", g, w)
    return len(gates) * M


def small_case_test():
    """Exhaustively verify Query(k), exact privacy SD = 2^-k, Reconstruct(B), global §5 kind-3, E2E PIR, and split-db."""
    trits = [(0, 0), (1, 0), (0, 1)]
    trit_to_int = {tv: idx for idx, tv in enumerate(trits)}
    checked = 0

    # 1. Exhaustive Query(k) functional, exact-gate-count, exact-privacy-SD, and global kind-3 verification
    for k in (2, 4, 6, 8):
        cq, (t0, t1), zs, q1, q2, use_a1 = build_tri_query(k)
        outs = [q1[0], q1[1], q2[0], q2[1], use_a1]
        assert cq.size(outs) == 5 * k + 9
        assert len(cq.nodes) - (k + 2) == 5 * k + 9
        assert all(nd[0] != "not" for nd in cq.nodes)

        hist_q1 = [[0, 0, 0] for _ in range(3)]
        hist_q2 = [[0, 0, 0] for _ in range(3)]
        q_vecs = []
        for ti, tv in enumerate(trits):
            for zv in range(1 << k):
                zbits = tuple((zv >> bi) & 1 for bi in range(k))
                q_vecs.append(tv + zbits)
                got = cq.evaluate(list(tv) + list(zbits), outs)
                r = zv % 3
                want_q1 = (ti - r) % 3
                want_q2 = (ti + r) % 3
                want_use = 1 if r != 0 else 0
                assert trit_to_int[(got[0], got[1])] == want_q1
                assert trit_to_int[(got[2], got[3])] == want_q2
                assert got[4] == want_use
                hist_q1[ti][want_q1] += 1
                hist_q2[ti][want_q2] += 1
                checked += 5

        # Exact statistical distance == 1 / 2^k between every pair of distinct targets t != t'
        denom = 1 << k
        for h in (hist_q1, hist_q2):
            for t_a in range(3):
                for t_b in range(3):
                    sd_num = sum(abs(h[t_a][v] - h[t_b][v]) for v in range(3))
                    want_num = 0 if t_a == t_b else 2   # SD = sd_num / (2 * 2^k) = 1 / 2^k
                    assert sd_num == want_num, ("privacy_sd", k, t_a, t_b, sd_num)
        checked += _verify_global_kind3(cq, outs, [t0, t1] + zs, q_vecs)

    # 2. Exact gate count of headline Query(k = 128) + functional spot check across deterministic vectors
    c128, _, _, q1_128, q2_128, u_128 = build_tri_query(128)
    outs128 = [q1_128[0], q1_128[1], q2_128[0], q2_128[1], u_128]
    assert c128.size(outs128) == 5 * 128 + 9 == 649
    assert all(nd[0] != "not" for nd in c128.nodes)
    st = 0x123456789ABCDEF0FEDCBA9876543210
    for step in range(256):
        st = (st * 6364136223846793005 + 1442695040888963407) & ((1 << 128) - 1)
        ti = step % 3
        zbits = [(st >> bi) & 1 for bi in range(128)]
        got = c128.evaluate(list(trits[ti]) + zbits, outs128)
        r = st % 3
        assert trit_to_int[(got[0], got[1])] == (ti - r) % 3
        assert trit_to_int[(got[2], got[3])] == (ti + r) % 3
        assert got[4] == (1 if r != 0 else 0)
        checked += 5

    # 3. Exhaustive end-to-end PIR + Reconstruct gate count & honest-execution global kind-3 check on B = 2 (n0 = 6)
    B_sm = 2
    cr, u_w, o_w, a1_w, a2_w, out_w = build_tri_reconstruct(B_sm)
    assert cr.size([out_w]) == 5 * B_sm - 3
    assert all(nd[0] != "not" for nd in cr.nodes)
    cq2, _, _, q1_2, q2_2, ua_2 = build_tri_query(2)
    outs_q2 = [q1_2[0], q1_2[1], q2_2[0], q2_2[1], ua_2]
    honest_rec_vecs = []
    for x_int in range(1 << (3 * B_sm)):
        A = [(x_int >> u) & 1 for u in range(B_sm)]
        B = [(x_int >> (B_sm + u)) & 1 for u in range(B_sm)]
        C = [(x_int >> (2 * B_sm + u)) & 1 for u in range(B_sm)]
        ds1 = [[B[u] ^ C[u] for u in range(B_sm)],
               [A[u] ^ C[u] for u in range(B_sm)],
               [A[u] ^ B[u] for u in range(B_sm)]]
        ds2 = [A, B, C]
        for idx in range(3 * B_sm):
            ti, oi = idx // B_sm, idx % B_sm
            for zv in range(4):
                zbits = [(zv >> bi) & 1 for bi in range(2)]
                qv = cq2.evaluate(list(trits[ti]) + zbits, outs_q2)
                idx1 = qv[0] + 2 * qv[1]
                idx2 = qv[2] + 2 * qv[3]
                use1 = qv[4]
                a1 = ds1[idx1]
                a2 = ds2[idx2]
                rec_in = [use1, oi] + a1 + a2
                got_bit = cr.evaluate(rec_in, [out_w])[0]
                want_bit = (x_int >> idx) & 1
                assert got_bit == want_bit, ("e2e", x_int, idx, zv, got_bit, want_bit)
                honest_rec_vecs.append(tuple(rec_in))
                checked += 1
    checked += _verify_global_kind3(cr, [out_w], [u_w] + o_w + a1_w + a2_w, list(set(honest_rec_vecs)))

    # 4. Exact Reconstruct gate count for B = 4, 8, 16 + split-db MUX tree checks
    for B_t in (4, 8, 16):
        cr_t, _, _, _, _, out_t = build_tri_reconstruct(B_t)
        assert cr_t.size([out_t]) == 5 * B_t - 3
        checked += 1
    for n_sp in (2, 3, 4, 5, 6, 8, 10):
        cs = Circuit()
        ell = (n_sp - 1).bit_length()
        sw = [cs.input() for _ in range(ell)]
        xw = [cs.input() for _ in range(n_sp)]
        om = build_mux_tree(cs, xw, sw)
        assert cs.size([om]) == 3 * (n_sp - 1)
        if n_sp <= 6:
            for xv in range(1 << n_sp):
                xb = [(xv >> j) & 1 for j in range(n_sp)]
                for iv in range(n_sp):
                    ib = [(iv >> j) & 1 for j in range(ell)]
                    assert cs.evaluate(ib + xb, [om])[0] == xb[iv]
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
        "kc": "p" if pt["kc"] == "perfect" else str(pt["kc"]),
        "kp": "p" if pt["kp"] == "perfect" else str(pt["kp"]),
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
        noms = [
            {"n": str(d["n"]), "x": d["X"], "a": str(d["a"]), "y": d["Y"], "b": str(d["b"])}
            for d in nominated_direct_sums()
            if d["n"] == 10 ** k_val
        ]
        print(json.dumps({
            "mode": "size",
            "k": k_val,
            "count": len(pts),
            "pts": [_fmt_point(p) for p in pts],
            "nominations": noms,
        }))
        return
    raise ValueError(f"unsupported mode: {mode!r}")


if __name__ == "__main__":
    main()
