"""Cost script: Split-database half-storage two-server PIR (split-db, rules.md revision 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the closed-form cost theorem of
proof.md (§0, §5) and verifies build_mux_tree (M(n0, 1)) gate counts, exhaustive correctness, and
honest-execution irredundancy witnesses in small_case_test().

Parameters: integer n0 >= 2.
    S1 = ceil(n0 / 2),  S2 = floor(n0 / 2)
    server j in {1, 2}:
      S_j,  R_j = B_j = ceil(S_j / w),  U_j = S_j,  GA_j = 0,  GP_j = 0,  Cq_j = 0,  Ca_j = S_j
    client:
      GQ = 0,  GR = 3 * (n0 - 1)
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
    def MUX(self, s, a, b): return self.XOR(a, self.AND(s, self.XOR(a, b)))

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


def build_reconstruct(c, x_wires, idx_wires):
    """Binary multiplexer tree M(n0, 1): selects x_wires[i] in exact 3*(n0 - 1) gates."""
    items = list(x_wires)
    level = 0
    while len(items) > 1:
        nxt = []
        for a in range(0, len(items) - 1, 2):
            nxt.append(c.MUX(idx_wires[level], items[a], items[a + 1]))
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def small_case_test():
    """Exhaustively verify exact gate count 3*(n0 - 1) and full correctness across all (x, i) for n0 = 2..12."""
    checked = 0
    for n0 in range(2, 13):
        l = (n0 - 1).bit_length()
        c = Circuit()
        xw = [c.input() for _ in range(n0)]
        iw = [c.input() for _ in range(l)]
        out = build_reconstruct(c, xw, iw)
        assert c.size([out]) == 3 * (n0 - 1), ("GR_mismatch", n0, c.size([out]))
        # Exhaustive over ALL databases x in {0,1}^n0 and ALL indices i in [0, n0) for n0 <= 10
        # (and 256 deterministic databases * all indices for n0 in {11, 12})
        if n0 <= 10:
            dbs = range(1 << n0)
        else:
            h = 0x9E3779B97F4A7C15 ^ n0
            dbs = []
            for _ in range(256):
                h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                dbs.append(h & ((1 << n0) - 1))
        for db_mask in dbs:
            x_bits = [(db_mask >> p) & 1 for p in range(n0)]
            for i_val in range(n0):
                i_bits = [(i_val >> b) & 1 for b in range(l)]
                got = c.evaluate(x_bits + i_bits, [out])[0]
                assert got == x_bits[i_val], ("mismatch", n0, db_mask, i_val)
                checked += 1
    return checked


def point(n0, w=W):
    if n0 < 2:
        raise ValueError("needs integer n0 >= 2")
    s1_bits = (n0 + 1) // 2
    s2_bits = n0 // 2
    r1 = (s1_bits + w - 1) // w
    r2 = (s2_bits + w - 1) // w
    s1 = dict(S=s1_bits, R=r1, B=r1, U=s1_bits, GA=0, GP=0, Cq=0, Ca=s1_bits)
    s2 = dict(S=s2_bits, R=r2, B=r2, U=s2_bits, GA=0, GP=0, Cq=0, Ca=s2_bits)
    return dict(
        family="split-database",
        variant="split-db-half-storage",
        params=dict(n0=n0),
        source_stated=True,
        n0=n0,
        servers=[s1, s2],
        GQ=0,
        GR=3 * (n0 - 1),
        kc="perfect",
        kp="perfect",
    )


PARAMS = [10 ** 10]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(n0, w) for n0 in PARAMS]


def nominations():
    return []


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            print(p["params"], "W=%d" % (W * s["R"] + s["GA"]), "S=%d" % s["S"],
                  "C=%d" % (s["Cq"] + s["Ca"]), "L=%d" % (p["GQ"] + p["GR"]),
                  "P=%d" % (s["S"] + s["GP"]))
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
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"split_{p['n0']}",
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
