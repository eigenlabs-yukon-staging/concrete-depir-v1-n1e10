# Cyclic-Orbit 2D-Tiled `K_{6c}^{(3)}` Woodruff–Yekhanin Two-Server PIR (`wy-kb3-tile-cyclic`) at `n = 10^{10}`

> Written against `rules.md` revision 6.4, sections 2 to 8. This scheme combines balanced `K`-chunk 2D bilinear tiling
> with descending-size power-of-two aligned sub-tables (`0` addressing gates) and a closed-form, zero-NOT, zero-ODC
> cyclic-orbit 3-subset unranker over `Z_{6c}` (`c = 2^{k_exp} + 1, k_exp ≥ 3`) covering all
> `H_ne = C(6c, 3) − 2c = 18 c^2 (2c − 1) = (6c) · (3c) · (2c − 1)` non-equilateral 3-subsets of `Z_{6c}`. Every cost
> below is exact for the circuits constructed in `costs.py`.

Notation. `w = 32,768 = 2^{15}` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` outside `0 ≤ b ≤ a`).
`[N] = {0, …, N − 1}`. All bit arithmetic is over `F_2`: `⊕` is XOR, `∧` is AND, `∨` is OR. A **Fermat-factor integer**
is any integer `D ≥ 1` of the form `D = 2^s · d` where `s ≥ 0` and either `d = 1` or `d = 2^k + 1` (`k ≥ 1`).

---

## 0. The theorem

**Theorem (`wy-kb3-tile-cyclic`).** Let `k_exp ≥ 3`, `m ≥ 4`, `b ≥ 1`, and `K ≥ 1` be integers such that `m = 2^{s_m} · d_m`
and `b = 2^{s_b} · d_b` are Fermat-factor integers (`d_m, d_b ∈ {1} ∪ {2^k + 1 : k ≥ 1}`) and `g_lo = ⌊m / K⌋ ≥ 2`.
Put `c = 2^{k_exp} + 1`, `B = 6·c`, `h = 3·c`, `qm1 = 2·c − 1`, `H_ne = B · h · qm1 = 18 c^2 (2c − 1) = C(B, 3) − 2·c`,
`P_pairs = C(B, 2)`, `r_hi = m mod K`, `g_hi = g_lo + 1`, `Q_G = r_hi · 2^{g_hi} + (K − r_hi) · 2^{g_lo}`,
`eb_eq = (B − 3)·m·b`, `eb_full = (B − 2)·m·b`, and `n_0 = H_ne · m^3 · b`. Suppose

    16,384 = w / 2 < eb_eq < eb_full ≤ w = 32,768,

so every sub-table record (both equilateral-chord records of length `eb_eq` and non-equilateral-chord records of length
`eb_full`) fits inside `r_blk = 1` 4 KiB block with `2 · eb_eq > w`. Then there is a two-server information-theoretic
PIR scheme (`wy-kb3-tile-cyclic`) for databases of `n_0` bits, with perfect correctness (`ε_c = 0`, `kc = p`) and
perfect one-server privacy (`ε_p = 0`, `kp = p`), whose circuits have, for each server `j ∈ {1, 2}`:

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `(P_pairs · Q_G^2 − 1) · w + eb_eq` |
| `R_j` (read nodes) | `P_pairs · K^2` |
| `B_j` (distinct blocks read) | `P_pairs · K^2` |
| `U_j` (distinct stored bits used) | `3 · H_ne · m · b · K^2` |
| `G_A,j` (answer gates) | `B · m · b · ((C(B − 1, 2) − 1) · K^2 − 1)` |
| `G_P,j` (preprocessing gates) | `3 · H_ne · m · b · (Q_G − K − m) · (Q_G − K)` |
| `C_q,j`, `C_a,j` (message lengths) | `B · m`, `B · m · b` |

and, for the client:

    G_Q = GQ_unrank(k_exp, m, b) + B · m,
    G_R = 3 · B · m · b + 2 · b − 3,

where `GQ_unrank(k_exp, m, b)` is the procedure-defined exact reachable gate count of the zero-NOT index-only
unranking circuit `build_unrank_cyclic_tile(k_exp, m, b)` (`i ∈ [n_0) ↦ (oh, cw)`, zero coin inputs) in §3.2 and
`costs.py`, and `+ B · m` is the closed-form count of the disjoint coin-masking XOR layer `q_2[j] = u[j] ⊕ oh[j]`.

Hence the scored costs of a native point are:

    W = w · P_pairs · K^2 + B · m · b · ((C(B − 1, 2) − 1) · K^2 − 1),
    S = (P_pairs · Q_G^2 − 1) · w + eb_eq,
    C = B · m · (1 + b),
    L = GQ_unrank(k_exp, m, b) + B · m + 3 · B · m · b + 2 · b − 3,
    P = S + 3 · H_ne · m · b · (Q_G − K − m) · (Q_G − K),

with `ε_c = ε_p = 0` (`perfect`).

**Corollary (Headline point `c17_m17_b12_K2` at `n = 10^{10}`, `pad`).** Instantiating `k_exp = 4` (`c = 17, B = 102,
h = 51, qm1 = 33, H_ne = 171,666, P_pairs = 5,151`), `m = 17 (= 2^4 + 1)`, `b = 12 (= 4 · (2^1 + 1))`, `K = 2`
(chunk widths `[9, 8]`, `Q_G = 2^9 + 2^8 = 768`, `eb_eq = 99 · 17 · 12 = 20,196`, `eb_full = 100 · 17 · 12 = 20,400`,
both in `(16,384, 32,768]`) covers `n_0 = 171,666 · 17^3 · 12 = 10,120,740,696 ≥ 10^{10}` bits, satisfies
`5 · 10^9 ≤ S ≤ 10^{14}`, and achieves exact scored costs at `n = 10^{10}` (`pad`, `rules.md` §5.3):

    W = 1,095,369,432,
    S = 99,555,194,425,060,
    C = 22,542,
    L = 71,269   (G_Q = 7,090 + 1,734 = 8,824, G_R = 62,445),
    P = 159,831,454,381,588,

with `W · L = 78,065,884,049,208` and `W · C = 24,691,817,736,144`.

---

## 1. Cyclic-orbit bijection on `Z_{6c}`, multilinear polynomial, and storage layout

### 1.1 Exact rectangle cyclic-orbit bijection for non-equilateral 3-subsets of `Z_{6c}`

Consider the cyclic translation action `(a, {u, v, w}) ↦ {u + a, v + a, w + a} (mod B)` of `Z_B` (`B = 6c`, `c = 2^{k_exp} + 1 ≥ 9`)
on all `C(B, 3)` 3-subsets of `Z_B`. A 3-subset has a non-trivial stabilizer under `Z_B` if and only if its three
cyclic gaps are equal (`d_1 = d_2 = d_3 = 2c`), i.e., it is one of the `2c` **equilateral triples**
`{a, a + 2c, a + 4c}` (`a ∈ [2c]`). Removing these `2c` equilateral triples leaves:

    H_ne = C(6c, 3) − 2c = 6c · ((6c − 1)(6c − 2) − 2) / 6 = 6c · 3c · (2c − 1) = B · h · (2c − 1)

non-equilateral 3-subsets, on which `Z_B` acts **freely**, partitioning them into `M_ne(6c) = 3c · (2c − 1) = h · qm1`
orbits of size `B` — an **exact `h × qm1` rectangle with zero holes and zero remainder**.

**Canonical gap characterization:** Every non-equilateral 3-subset induces three cyclic gaps `(d_1, d_2, d_3)` with
`d_1, d_2, d_3 ≥ 1`, `d_1 + d_2 + d_3 = 6c`, and `(d_1, d_2, d_3) ≠ (2c, 2c, 2c)`. Among its three cyclic rotations,
there is a **unique** rotation satisfying:

    1 ≤ d_1 < d_3   AND   1 ≤ d_2 ≤ d_3   (equivalently, 2 d_1 + d_2 ≤ 6c − 1 and d_1 + 2 d_2 ≤ 6c).

Indeed, if one gap is strictly largest it must sit in `d_3`; if two gaps tie for largest (`g < G = G`), the strictly
smallest gap `g` must sit in `d_1`, giving `(g, G, G)`. Partition all `M_ne(6c)` canonical gap pairs `(d_1, d_2)` by `d_1`:
- *Left piece (`1 ≤ d_1 ≤ 2c − 1`):* Since `2 d_1 + d_2 ≤ 6c − 1` is implied by `d_1 + 2 d_2 ≤ 6c` throughout
  `1 ≤ d_1 ≤ 2c − 1`, row `d_1` has `1 ≤ d_2 ≤ ⌊(6c − d_1)/2⌋ = h − ⌈d_1/2⌉`. Writing `y = d_1 − 1 ∈ [0, 2c − 2]`,
  `y_hi = ⌊y/2⌋ ∈ [0, c − 1]`, `par = y mod 2`, `k = y_hi + 1 ∈ [1, c]`, row `y` has length `h − k`, leaving `k`
  unused columns `x ∈ [h − k, h − 1]` in the `h`-wide rectangle. Note that for `k ∈ [1, c − 1]`, BOTH `par = 0`
  (`y = 2k − 2`) and `par = 1` (`y = 2k − 1`) occur, whereas for `k = c` ONLY `par = 0` (`y = 2c − 2`) occurs.
- *Right piece (`2c ≤ d_1 ≤ 3c − 1`):* Putting `k = h − d_1 ∈ [1, c]`, the constraint `2 d_1 + d_2 ≤ 6c − 1` gives
  `1 ≤ d_2 ≤ 2k − 1` (for `d_1 = 2c` [`k = c`], this is `1 ≤ d_2 ≤ 2c − 1`, automatically excluding `(2c, 2c)`!).
- *Exact 4-case rectangle folding `(x, y) ∈ [0, h) × [0, 2c − 1) ↦ (d_1, d_2)`:*
  - **Case 1 (`x + k < h`):** `(d_1, d_2) = (y + 1, x + 1)` (covers all Left-piece pairs).
  - **Case 2 (`x + k ≥ h, par = 0`):** `(d_1, d_2) = (h − k, h − x)` (for each `k ∈ [1, c]`, covers `d_2 ∈ [1, k]` of row `d_1 = h − k`).
  - **Case 3 (`x + k > h, par = 1`):** `(d_1, d_2) = (h − k, k + h − x)` (for each `k ∈ [1, c − 1]`, covers `d_2 ∈ [k + 1, 2k − 1]` of row `d_1 = h − k`).
  - **Case 4 (`x + k = h, par = 1`):** There are exactly `c − 1` such points (`k = 1, …, c − 1`, since `par = 1` never occurs at `k = c`). Map `(x = h − k, y = 2k − 1)` to `(d_1, d_2) = (2c, c + k)`, covering the remaining `c − 1` pairs `d_2 ∈ [c + 1, 2c − 1]` of row `d_1 = 2c = h − c`.

  Notice the crucial unification of `d_{12} = d_1 + d_2` in Cases 3 and 4:
  - In Case 3 (`x + k > h, par = 1`): `d_{12} = (h − k) + (k + h − x) = 2h − x = B − x`.
  - In Case 4 (`x + k = h, par = 1`): `d_{12} = 2c + (c + k) = h + k = 2h − (h − k) = 2h − x = B − x`.
  Hence in BOTH Case 3 and Case 4 (`x + k ≥ h, par = 1`), `d_{12} = B − x`, while in Case 2 (`x + k ≥ h, par = 0`),
  `d_{12} = B − (x + k)`. Moreover, across all four cases, `1 ≤ d_1 ≤ 3c − 1 = h − 1` and `2 ≤ d_{12} ≤ 4c − 1`
  (Case 1: `y + x + 2 ≤ (2c − 2) + (2c − 1) + 2 = 4c − 1`; Case 2: `d_{12} ≤ 3c`; Cases 3–4: `x ≥ 2c + 1 ⇒ B − x ≤ 4c − 1`).

Therefore `(a, x, y) ∈ [B] × [h] × [qm1] ↦ (u, v, w) = (a, (a + d_1) mod B, (a + d_{12}) mod B)` is an exact bijection
onto all `H_ne` non-equilateral 3-subsets of `Z_B`, assigning each triple a canonical ordered vertex triple `(u, v, w)`.

### 1.2 Mixed-radix database indexing and multilinear polynomial

Factor the Fermat-factor integers `m = 2^{s_m} · d_m` and `b = 2^{s_b} · d_b`, and observe `B = 2 · 3 · c`,
`h = 3 · c`, `qm1 = 2c − 1`. Pull all `s_tot = s_b + 1 + 3 s_m` power-of-two factors to the least-significant bits
of the index `i ∈ [0, n_0)` (`n_0 = H_ne · m^3 · b`):

    i = b_lo + 2^{s_b} · (a_0 + 2 · (c0_lo + 2^{s_m} · (c1_lo + 2^{s_m} · (c2_lo + 2^{s_m} · Q_odd)))),

where `Q_odd ∈ [0, d_m^3 · c^2 · 9 · d_b · qm1)` encodes `(c0_hi, c1_hi, c2_hi, a_c, x_c, a_r3, x_r3, b_hi, y)` in
mixed radix with radices `(d_m, d_m, d_m, c, c, 3, 3, d_b)` (skipping any radix equal to `1`) and top quotient
`y ∈ [0, qm1)` (requiring zero division for `y`). Reconstructing `c_r = c_r_lo + 2^{s_m} c_r_hi ∈ [m]` (`r ∈ {0, 1, 2}`),
`cw = b_lo + 2^{s_b} b_hi ∈ [b]`, `a = a_0 + 2(3 a_c + a_r3) ∈ [B]`, `x = 3 x_c + x_r3 ∈ [h]` gives a bijection between
`i ∈ [0, n_0)` and all `H_ne · m^3 · b` tuples `(u, v, w, c_0, c_1, c_2, cw)` where `{u, v, w}` runs over all `H_ne`
non-equilateral 3-subsets of `[B]`.

For each word bit `j ∈ [b]`, define the homogeneous degree-3 multilinear polynomial over `F_2` in `B · m` variables
`u_vec = (u_vec[p, x_p])_{p ∈ [B], x_p ∈ [m]}`:

    F_j(u_vec) = ⊕_{(a,x,y)} ⊕_{c_0, c_1, c_2 ∈ [m]} x[a, x, y, c_0, c_1, c_2, j] · u_vec[u, c_0] · u_vec[v, c_1] · u_vec[w, c_2].

Its partial derivative `D[p, x_p, j](u_vec) = ∂ F_j / ∂ u_vec[p, x_p] (u_vec)` sums over all `C(B − 1, 2) − 1` pairs
`{p_1 < p_2} ⊆ [B] \ {p}` such that `{p, p_1, p_2}` is non-equilateral (i.e., every pair in `[B] \ {p}` except the
unique equilateral-chord pair `{p + 2c, p + 4c} (mod B)`!).

### 1.3 Balanced `K`-chunk 2D tiling and descending-size aligned storage layout (`0` addressing gates, §5 kind 1)

Partition the `m` coordinates of every vertex `p ∈ [B]` into `K` disjoint contiguous chunks `ch ∈ [K]` of widths
`g_0 = … = g_{r_hi − 1} = g_hi = ⌊m/K⌋ + 1` and `g_{r_hi} = … = g_{K − 1} = g_lo = ⌊m/K⌋ ≥ 2`, with starting offsets
`start(ch) = Σ_{t < ch} g_t`. For every unordered pair `pi ∈ [P_pairs]` (`{p_1 < p_2} ⊆ [B]`) and chunk pair
`(ca, cb) ∈ [K]^2`, form sub-table `T[pi, ca, cb]` of `2^{g_{ca} + g_{cb}}` records indexed by `(v_a, v_b) ∈ {0,1}^{g_{ca}} × {0,1}^{g_{cb}}`.
- If `{p_1, p_2}` is **not** an equilateral-chord pair (`p_2 − p_1 ∉ {2c, 4c}`): there are `P_pairs − B` such pairs,
  each belonging to `B − 2` non-equilateral triples; each record stores `eb_full = (B − 2) · m · b` bits.
- If `{p_1, p_2}` **is** an equilateral-chord pair (`p_2 − p_1 ∈ {2c, 4c}`): there are `B` such pairs, each belonging
  to `B − 3` non-equilateral triples (excluding the unique third equilateral vertex); each record stores
  `eb_eq = (B − 3) · m · b` bits.

By hypothesis `w / 2 < eb_eq < eb_full ≤ w`, so every record occupies `r_blk = 1` aligned `w`-bit block, and `2 · eb_eq > w`
so no two records fit inside one block. Sort all `P_pairs · K^2` sub-tables in **descending order of their power-of-two
size `2^{g_{ca} + g_{cb}}`**, placing non-equilateral pairs before equilateral-chord pairs inside each size tier.
- Because `2^{2 g_hi}` is a multiple of `2^{g_hi + g_lo}`, which is a multiple of `2^{2 g_lo}`, every sub-table's base
  block offset is a compile-time multiple of its own power-of-two size `2^{g_{ca} + g_{cb}}`. Hence computing every
  read address `(base_offset | (v_a << g_{cb}) | v_b)` is pure bit concatenation (**`0` addressing gates**!).
- The total number of sub-table blocks is `P_pairs · (Σ_{ca, cb} 2^{g_{ca} + g_{cb}}) = P_pairs · Q_G^2`.
- The very last sub-table belongs to an equilateral-chord pair in the smallest `(g_lo, g_lo)` tier, so its final
  record needs only `eb_eq` bits, giving exact storage:

      S_j = (P_pairs · Q_G^2 − 1) · w + eb_eq.

---

## 2. Protocol, correctness (`ε_c = 0`), and one-server privacy (`ε_p = 0`)

- **Preprocess (`Preprocess_1, Preprocess_2`):** Both servers compute identical sub-tables `T[pi, ca, cb]` from `x`
  via the shared-1D / disjoint-2D XOR schedule of §4.1.
- **Query (`Query(i; u)`):** Given `i ∈ [n_0)` and uniform `u ∈ {0, 1}^{B·m}`, `build_query_cyclic_tile` outputs the
  weight-3 indicator `oh ∈ {0, 1}^{B·m}` (equal to `1` at `(u, c_0), (v, c_1), (w, c_2)`), `q_2 = u ⊕ oh`, and the
  `⌈log₂ b⌉`-bit word index `cw`. The client sends `q_1 = u` to server 1 (free wiring), `q_2` to server 2 (`C_q,j = B·m`),
  and retains `(oh, cw)`.
- **Answer (`Answer_j(q_j)`):** Server `j` issues `R_j = P_pairs · K^2` statically distinct single-block reads
  (one per `(pi, ca, cb)` at address `base(pi, ca, cb) | q_j[p_1, ca] | q_j[p_2, cb]`, `B_j = R_j`, `0` addressing gates).
  Total useful bits read:

      U_j = K^2 · ((P_pairs − B) · eb_full + B · eb_eq) = K^2 · (P_pairs (B − 2) − B) · m · b = 3 · H_ne · m · b · K^2.

  For each `(p, x_p, j) ∈ [B] × [m] × [b]`, Server `j` XORs the `(C(B − 1, 2) − 1) · K^2` fetched bits corresponding
  to all non-equilateral triples containing `p` to obtain `a_j[p, x_p, j] = D[p, x_p, j](q_j)` (`C_a,j = B · m · b`).
- **Reconstruct (`Reconstruct(oh, cw, a_1, a_2)`):** For each `j ∈ [b]`, compute
  `word[j] = ⊕_{q=0}^{B·m−1} (oh[q] ∧ (a_1[q, j] ⊕ a_2[q, j]))`, then select `word[cw]` via `build_mux_tree_gen(b)`.

**Correctness (`ε_c = 0`):** Every database bit `x[i]` sits on a unique non-equilateral degree-3 monomial
`M_e(u_vec) = u_vec[q_0] u_vec[q_1] u_vec[q_2]` in `F_{cw}`. For target support `Q = {q_0, q_1, q_2}` (`|Q| = 3`),
`word[j] = ⊕_{q ∈ Q} (D[q, j](u) ⊕ D[q, j](u ⊕ 1_Q))`. Every monomial `e ≠ Q` has `|Q ∩ e| ∈ {0, 1, 2}` and cancels
identically over `F_2`, while `e = Q` evaluates to `1`, yielding `word[j] = x[u, v, w, c_0, c_1, c_2, j]` for all
`j ∈ [b]`, and `build_mux_tree_gen` outputs `word[cw] = x[i]` with probability `1`.

**Privacy (`ε_p = 0`):** `q_1 = u` and `q_2 = u ⊕ oh` are each marginally uniform on `{0, 1}^{B·m}` for every `i`.

---

## 3. Exact gate counts and §5 kind-3 irredundancy

All circuits use only 2-input `B_2` gates with **zero standalone NOT gates**.

### 3.1 Preprocess: `G_P,j = 3 · H_ne · m · b · (Q_G − K − m) · (Q_G − K)`

Each of the `H_ne` non-equilateral triples and `b` word bits independently computes its three 2D pair-table
contributions (`T_{01}, T_{02}, T_{12}`) via `build_preprocess_triple_flex(m, K)` in `costs.py`:
- Shared 1D chunk subsets `L_0, L_1, L_2` of Hamming weight `≥ 2`: `3 · m^2 · (Q_G − K − m)` XOR gates (since each
  chunk of width `g_ch` has `2^{g_ch} − 1 − g_ch` masks of weight `≥ 2`, summing to `Q_G − K − m`).
- Disjoint 2D subsets where both masks have weight `≥ 2` (masks of weight 1 reuse `L_0, L_1, L_2` with 0 gates):
  `3 · m · (Q_G − K − m)^2` XOR gates.
- Total per `(triple, word_bit)`: `3 · m · (Q_G − K − m) · (m + (Q_G − K − m)) = 3 · m · (Q_G − K − m) · (Q_G − K)`.
- Summing over all `H_ne · b` independent `(triple, word_bit)` cubes gives `G_P,j = 3 · H_ne · m · b · (Q_G − K − m) · (Q_G − K)`.
  Each output bit is a distinct linear combination of independent inputs `x`, so every gate is §5 kind-3 irredundant.

### 3.2 Query: `G_Q = GQ_unrank(k_exp, m, b) + B · m` (zero NOTs, zero ODCs)

`Query(i; u)` decomposes into two strictly disjoint stages:
1. The **index-only unranking circuit** `build_unrank_cyclic_tile(k_exp, m, b)` (`i ∈ [n_0) ↦ (oh, cw)`, zero coin
   inputs), whose exact reachable gate count `GQ_unrank(k_exp, m, b)` is the submission's sole procedure-defined count
   (§8.5; `7,090` gates at `(4, 17, 12)`).
2. The **one-time-pad coin-masking layer** `q_2[j] = u[j] ⊕ oh[j]` (`j ∈ [B · m]`). Because each `u[j]` is an
   independent fresh coin input wire not entering `build_unrank_cyclic_tile` and every output wire `oh[j]` is
   non-constant over `i ∈ [n_0)` (each coordinate `(blk, coord)` is active on `3 H_ne m^2 b / B > 0` valid indices and
   inactive on the remainder), none of the `B · m` XOR gates can fold to a wire/constant or merge with any gate of
   `build_unrank_cyclic_tile` or with one another. Hence the masking layer adds **exactly `B · m`** irredundant
   2-input gates (`1,734` at `(4, 17, 12)`), proving `G_Q = GQ_unrank(k_exp, m, b) + B · m` (`7,090 + 1,734 = 8,824`)
   identically over the entire parameter range.

`build_unrank_cyclic_tile(k_exp, m, b)` in `costs.py` cascades five zero-NOT stages using signed literals:

- **Stage 4.2a — Fermat-factor mixed-radix index extraction (`build_divmod_2kp1_lit`):**
  The `s_tot = s_b + 1 + 3 s_m` LSB bits give `(b_lo, a_0, c0_lo, c1_lo, c2_lo)` with `0` gates. The remaining odd
  quotient `Q_odd` is divided sequentially by the odd Fermat factors `(d_m, d_m, d_m, c, c, 3, 3, d_b)` (skipping any `1`)
  using `build_divmod_2kp1_lit(c, x_lits, k, max_x)` (`D = 2^k + 1, k ≥ 1, 0 ≤ X ≤ max_x`), leaving `y ∈ [0, 2c − 1)`
  directly as the top quotient. For `j = n − 1` down to `0`, `build_divmod_2kp1_lit` maintains `rem_lits` and its exact
  canonical upper bound `hi_rem` (initially `rem_lits = []`, `hi_rem = 0`):
  1. Form `cand_lits = [x_lits[j]] + rem_lits`, `hi_cand = min(2 · hi_rem + 1, max_x >> j)`, truncated to
     `w_c = bit_length(hi_cand)` wires.
  2. **Skip (`hi_cand < D`):** `q_j = 0` identically (omitted); set `rem_lits ← cand_lits`, `hi_rem ← hi_cand` (`0` gates).
  3. **Exact monotone comparator `q_j = [cand ≥ 2^k + 1]` (`D ≤ hi_cand ≤ 2D − 1 = 2^{k+1} + 1`):**
     - *Narrow (`hi_cand < 2^{k+1}`):* put `m_lo = bit_length(hi_cand − 2^k)` (`1 ≤ m_lo ≤ k`); when `c_k = 1`, only
       bits `0 .. m_lo − 1` can be `1`, so `q_j = c_k ∧ (c_0 ∨ c_1 ∨ … ∨ c_{m_lo − 1})`.
     - *Wide (`hi_cand ≥ 2^{k+1}`):* `m_lo = k` and `q_j = c_{k+1} ∨ (c_k ∧ (c_0 ∨ … ∨ c_{k − 1}))`.
  4. **Exact zero-ODC conditional subtraction `new_rem = cand − q_j · (2^k + 1)`:**
     - *Boundary (`hi_cand = D`):* `q_j = 1 ⇔ cand = 2^k + 1` (`new_rem = 0`), so `r_0 = c_0 ∧ ¬q_j`, `r_i = c_i`
       (`1 ≤ i < k`), `r_k = c_k ∧ ¬q_j`.
     - *`k = 1` (`D = 3, hi_cand > 3`):* `r_0 = c_0 ⊕ q_j`, `r_1 = c_1 ⊕ (c_0 ∧ q_j)`. Direct check on `q_j = 1`,
       `cand ∈ {3, 4, 5}`: `3 (011) → 0 (00)`, `4 (100) → 1 (01)`, `5 (101) → 2 (10)`.
     - *`k ≥ 2` (`hi_cand > D`):* set `need_bk = (j == 0) ∧ (hi_cand ≥ 2^{k+1})` and
       `max_b = k` if `need_bk`, else (`m_lo − 1` if `hi_cand < 2^{k+1}` else `k − 1`). Compute `r_0 = c_0 ⊕ q_j`,
       ripple borrows `b_1 = (¬c_0) ∧ q_j`, `b_{i+1} = (¬c_i) ∧ b_i` for `1 ≤ i < max_b`, `r_i = c_i ⊕ b_i` for
       `1 ≤ i ≤ min(k − 1, max_b)` and `r_i = c_i` for `max_b < i < k`, and top bit
       `r_k = c_k ⊕ q_j ⊕ b_k` if `need_bk` else `c_k ⊕ q_j`. Set `hi_rem ← D − 1`.

  **Whole-range inductive invariant for `build_divmod_2kp1_lit` (`k ≥ 2`, all `0 ≤ X ≤ max_x`):**
  Let `true_rem_j = (X >> j) mod D ∈ [0, 2^k]` be the exact mathematical remainder after processing bits `n − 1 .. j`.
  We prove by downward induction on `j = n − 1, …, 0` that:
  - **(I_div1)** All emitted quotient bits `q_{n−1}, …, q_j` equal the exact mathematical quotient bits of `⌊X / D⌋`.
  - **(I_div2)** Either `rem_lits` equals the canonical `(k + 1)`-bit binary encoding of `true_rem_j`, **OR**
    (`j > 0`, `true_rem_j = 2^k − 1`, and `rem_lits = (1, 1, …, 1)` representing `2^{k+1} − 1 = true_rem_j + 2^k`).

  *Inductive step (`j + 1 → j`):*
  - *Case A (`rem_lits` canonical after `j + 1`):* Then `cand_lits` equals the canonical binary encoding of
    `true_cand = 2 · true_rem_{j+1} + x_j ≤ hi_cand ≤ 2^{k+1} + 1`. Comparator step 3 therefore outputs exact `q_j`.
    For subtraction step 4, borrow `b_i = 1` iff `q_j = 1` and `c_0 = … = c_{i−1} = 0`, which requires
    `true_cand ≥ 2^k + 2^i`:
    - When `hi_cand < 2^{k+1}`, `2^k + 2^i ≤ hi_cand ⇔ i ≤ m_lo − 1`, so `b_i = 0` identically for all `i ≥ m_lo`,
      giving exact canonical `rem_lits = true_rem_j`.
    - When `hi_cand ≥ 2^{k+1}`, `b_k = 1` occurs inside `[0, 2^{k+1} + 1]` **solely at `true_cand = 2^{k+1}`**, where
      `true_rem_j = 2^k − 1` (`c_k = 0, q_j = 1, r_0 = … = r_{k−1} = 1`). At `j = 0`, `need_bk = True` includes `b_k`,
      yielding canonical `r_k = 0` (`true_rem_0 = 2^k − 1`). At `j > 0`, `need_bk = False` omits `b_k`, yielding
      `r_k = c_k ⊕ q_j = 1` and hence the unique noncanonical state `rem_lits = (1, 1, …, 1)` with `true_rem_j = 2^k − 1`!
      At every other `true_cand ≠ 2^{k+1}`, `b_k = 0` so `rem_lits` is canonical.
  - *Case B (`rem_lits = (1, 1, …, 1)` noncanonical after `j + 1`, so `true_rem_{j+1} = 2^k − 1` and `hi_cand ≥ 2^{k+1} − 2`):*
    Then `true_cand = 2(2^k − 1) + x_j = 2^{k+1} − 2 + x_j ∈ {2^{k+1} − 2, 2^{k+1} − 1}`. Because `k ≥ 2`,
    `true_cand ≥ 2^{k+1} − 2 ≥ 2^k + 2 > D`, so exact `q_j = 1` and exact `true_rem_j = 2^k − 3 + x_j ∈ {2^k − 3, 2^k − 2}`
    (which has top bit `0` and low `k` bits equal to `(true_cand − 1) mod 2^k`). Meanwhile, the circuit's wire vector
    is `cand_lits = (c_{k+1} = 1, c_k = 1, …, c_1 = 1, c_0 = x_j)`:
    - Since `c_k = 1` and `c_1 = 1` (`k ≥ 2`), BOTH the narrow comparator (`m_lo ≥ 2` since `hi_cand ≥ 2^{k+1} − 2 ⇒ hi_cand − 2^k ≥ 2^k − 2 ≥ 2`)
      and the wide comparator output **`q_j = 1`** (exact!).
    - In subtraction, `r_0 = x_j ⊕ 1`, `b_1 = ¬x_j`, `r_1 = 1 ⊕ b_1`, and because `c_1 = 1`, `b_2 = (¬c_1) ∧ b_1 = 0`,
      forcing **`b_2 = b_3 = … = b_k = 0`** identically! Hence `r_2 = … = r_{k−1} = 1` and `r_k = c_k ⊕ q_j ⊕ 0 = 1 ⊕ 1 = 0`
      (whether `need_bk` is `True` or `False`!), immediately restoring the **exact canonical** binary representation of
      `true_rem_j = 2^k − 3 + x_j`!

  At `j = 0`, `(I_div2)` excludes the noncanonical branch (`j > 0` fails), proving `build_divmod_2kp1_lit` outputs the
  exact quotient `⌊X / D⌋` and exact canonical remainder `X mod D` for **every** `k ≥ 1`, `max_x ≥ 0`, and `0 ≤ X ≤ max_x`.
- **Stage 4.2b — `3q + r` recombination (`build_mul3_plus_r_fermat`):**
  For `q ∈ [0, 2^k]` (`c = 2^k + 1, k = k_exp ≥ 3`) and `r = (r_1, r_0) ∈ [0, 2]` (satisfying `r_0 ∧ r_1 = 0`), split
  `q = q_lo + 2^k q_hi` (note `q_hi = 1 ⇒ q_lo = 0`). Then
  `3 q_lo + r = (q_lo[0] ⊕ r_0) + 2 · (q_lo[1..k−1] + q_lo + (r_1 ∨ (q_lo[0] ∧ r_0)))`
  (exact because `r_0 ∧ r_1 = 0 ⇒ r_1 ∧ (q_lo[0] ∧ r_0) = 0`), and adding `3 · 2^k q_hi` reduces to ORing `q_hi` into
  bits `k` and `k + 1` (since `q_hi = 1 ⇒ 3 q_lo + r = r ≤ 2 < 2^k`). Uses 1 single adder (`22` gates at `k = 4`, `0` global ODCs).
- **Stage 4.2b — Closed-form cyclic gap core (`build_core_6c_fermat`):**
  Given `x ∈ [0, 3c)` (`k + 2` bits) and `y = (y_hi, par) ∈ [0, 2c − 1)` (`k + 2` bits, `c = 2^k + 1, k ≥ 3`):
  1. Compute the low `k + 1` bits `xpk_low` and carry `c_{k+1}` of `x + y_hi + 1` (keeping intermediate carry `c_k`).
     Because `x[k+1] = 0 ⇒ x + y_hi + 1 ≤ 3·2^k < 3·2^k + 3 = h`, we have the exact identity
     `ge_h = [x + y_hi + 1 ≥ h] = x[k+1] ∧ (c_{k+1} ∨ [xpk_low ≥ 2^k + 3])`.
  2. Whenever `ge_h = 1` and `par = 1`, `y_hi ≤ 2^k − 1`, so `h ≤ xpk ≤ h + 2^k − 1 < h + 2^k`; thus
     `xpk = h ⇔ xpk_low[0..k−1] = (h mod 2^k)`, giving `is_hole_ge = par ∧ [xpk_low[:k] == h mod 2^k]`.
  3. Compute `y_p1 = y + 1` (`k + 2` bits) and `hk_lo = ((h − 1) − y_hi) mod 2^{k+1}` (`k + 1` bits); because
     `h − 1 − y_hi ∈ [2^{k+1} + 2, 2^{k+1} + 2^k + 2]`, its MSB is identically `hk[k + 1] = 1` (matching `2c = 2^{k+1} + 2`!).
     Select `d_1[i] = MUX(ge_h, y_p1[i], MUX(is_hole_ge, hk[i], (2c)_i))`.
  4. For `d_{12}` (`k + 3` bits): compute `d12_c1 = y_p1 + x + 1`. When `ge_h = 1`, form the low `k + 1` bits of
     `sub_term = (par ? x : xpk)` using the identities `xpk_low[0] ⊕ x[0] = ~y_hi[0]` and
     `par = 1 ⇒ y_hi[k] = 0 ⇒ xpk_low[k] ⊕ x[k] = c_k`. Compute `d12_r_lo = (B − sub_lo) mod 2^{k+1}`.
     In Case 2 (`par = 0`), `d12_r = B − xpk ≤ 3c < 2^{k+2}` so `d12_r[k+2] = 0`; in Cases 3–4 (`par = 1`),
     `d12_r = B − x ∈ [3·2^k + 4, 4·2^k + 3]`, so `d12_r ≥ 2^{k+2} ⇔ d12_r_lo[k] = 0`. Thus
     `d12_r_msb = par ∧ ~d12_r_lo[k]` and `d12_r[k+1] = ~d12_r_msb`. Furthermore, whenever `ge_h = 1`,
     `d12_c1 ∈ [3·2^k + 3, 5·2^k + 3]` also has `d12_c1[k+1] = ~d12_c1[k+2]`, so bits `k + 1` and `k + 2` share a
     single flip wire `flip_hi = ge_h ∧ (d12_c1[k+2] ⊕ d12_r_msb)`! Exact size `28 k + 23` gates (`135` at `k = 4`, `0` global ODCs).
- **Stage 4.2b — Modular addition (`build_add_mod_B_clean`) & split-half decoder (`build_onehot_gen_clean`):**
  For `a ∈ [0, B)` and `d ∈ [1, max_d]` (`max_d < B`), compute `s = a + d` and the carries `c_i` of `s + (2^{w_s} − B)`
  (carry-out `ge = [s ≥ B]`). Reusing the carry chain avoids recomputing `s ⊕ (s − B)`: for bit `i`, if `max_d − 1 < 2^i`
  then `s ≥ B ⇒ (s − B)_i = 0` so `res[i] = (~ge) ∧ s[i]`, else `res[i] = s[i] ⊕ (ge ∧ (kb_i ⊕ c_i))` (`45` gates for
  `d_1`, `49` gates for `d_{12}` at `B = 102`, `0` global ODCs). Decode `a, v, w ∈ [B]` into one-hot vectors
  `sel_0, sel_1, sel_2` via the balanced split-half decoder `build_onehot_gen_clean(B)` (`138` gates each at `B = 102`,
  `0` global ODCs).
- **Stage 4.2c — Per-block routing and gated one-hot decoding (completing `build_unrank_cyclic_tile`), plus coin masking:**
  Using `d_{01} = c_0 ⊕ c_1` and `d_{02} = c_0 ⊕ c_2`, each block `blk ∈ [B]` forms
  `en[blk] = (sel_0[blk] ∨ sel_1[blk]) ∨ sel_2[blk]` and `idx_u[blk] = (c_0 ⊕ (sel_1[blk] ∧ d_{01})) ⊕ (sel_2[blk] ∧ d_{02})`,
  and decodes `oh[blk, ·]` via `build_gated_onehot_gen_lit(m)`. This completes the index-only circuit
  `build_unrank_cyclic_tile` (`7,090` gates at `(4, 17, 12)`). Appending the disjoint `B · m = 1,734` coin-masking
  XOR gates `q_2[j] = u[j] ⊕ oh[j]` yields `G_Q = 7,090 + 1,734 = 8,824` gates, `0` NOTs, and `0` ODCs across the
  entire composite `Query` circuit.

### 3.3 Answer: `G_A,j = B · m · b · ((C(B − 1, 2) − 1) · K^2 − 1)`

For each of the `B · m · b` output bits `D[p, x_p, j]`, `build_answer_flex` XORs its `(C(B − 1, 2) − 1) · K^2`
fetched bits in a chain of `(C(B − 1, 2) − 1) · K^2 − 1` XOR gates (`0` addressing gates, `0` NOTs, `0` ODCs).

### 3.4 Reconstruct: `G_R = 3 · B · m · b + 2 · b − 3`

`build_reconstruct_flex` runs `b` parallel `B · m`-wide inner-product accumulators
`word[j] = ⊕_{q=0}^{B·m−1} (oh[q] ∧ (a_1[q, j] ⊕ a_2[q, j]))` (`b · (3 B m − 1)` gates) followed by the exact
`3(b − 1)`-gate binary MUX tree `build_mux_tree_gen(b)` selecting `word[cw]`:
total `b(3 B m − 1) + 3(b − 1) = 3 B m b + 2 b − 3` gates (`0` NOTs, `0` ODCs).

---

## 4. Verification summary (`costs.py` `small_case_test`)

Running `costs.py` with `{"mode": "small_case_test"}` under `python3 -W error` verifies:
1. **Exhaustive functional + FULL GLOBAL ODC checks** (`0` dead, `0` constant, `0` own-input, `0` non-descendant
   wire-replaceable gates, `0` NOTs) on every Query sub-module (`mul3_plus_r`, `core_6c`, `add_mod_B(d1)`,
   `add_mod_B(d12)`, `onehot(B)`) at both `k_exp = 3` (`B = 54`) and production `k_exp = 4` (`B = 102`), plus
   `build_divmod_2kp1_lit`, `build_gated_onehot_gen_lit(4, 5, 9, 17)`, and `build_mux_tree_gen(3, 12)`.
2. **Exhaustive bijection check** across all `24,786` (`k_exp = 3`) and `171,666` (`k_exp = 4`) non-equilateral triples.
3. **Exact `Preprocess_triple` gate count & functional check** on both balanced `(m = 4, K = 2)` and unbalanced `(m = 5, K = 2)`,
   **exact descending-size layout alignment check** on both `(3, 5, 2)` and production `(4, 17, 2)`, and **exact gate-level
   `Answer` check** on `B = 54`.
4. **Exhaustive all-valid-input `Unrank` verification (`verify_unrank_exhaustive_small`, §8.5)**: evaluates the
   procedure-defined index-only circuit `build_unrank_cyclic_tile` on **100% of ALL valid inputs `i ∈ {0, …, n_0 − 1}`**
   (zero coin inputs, zero sampling) across three complete small parameter sets — `(3, 4, 1)` (`1,586,304` inputs),
   `(3, 5, 1)` (`3,098,250` inputs), and `(3, 5, 3)` (`9,294,750` inputs) — totaling `13,979,304` exhaustive
   all-valid-input evaluations, verifying exact additive equality `GQ = GQ_unrank + B · m`, and proving **100% branch
   coverage** (`branches_covered = true`) of production `PARAMS = [(4, 17, 12, 2)]`.
5. **Composite `Query` zero-ODC scan** on both small `(3, 5, 3)` and full production `(4, 17, 12)` (`8,824` gates, `0`
   NOTs, `0` ODCs), **end-to-end 2-server PIR execution** on `(3, 5, 3, K = 2)`, and `Reconstruct` ODC check.

---

## 5. Relation to published work (§8 item 6)

The degree-3 partial-derivative two-server PIR framework follows Woodruff and Yekhanin (2005) and Beimel, Ishai,
Kushilevitz, and Raymond (2002), using multilinear degree-3 evaluation over `F_2` with per-server communication
`O(n^{1/3})`. Storing precomputed bilinear evaluations of the quadratic partial-derivative tables in 4 KiB blocks
adapts the table-lookup / four-Russians preprocessing approach to concrete block-RAM DEPIR.

What is new in `wy-kb3-tile-cyclic` is threefold: (1) removing the `2c` equilateral triples from `K_{6c}^{(3)}`
(`c = 2^{k_exp} + 1`) so that `Z_{6c}` acts freely on all `H_ne = (6c)(3c)(2c − 1)` non-equilateral 3-subsets,
giving a closed-form 4-case exact-rectangle cyclic-orbit bijection that eliminates `O(B)` colex combinatorial
unranking; (2) pairing this bijection with Fermat-factor `(m, b)` mixed-radix decoding, our zero-ODC restoring
divider `build_divmod_2kp1_lit`, carry-reuse modular adders, and balanced split-half one-hot decoders to build the
entire index-only `Unrank` circuit in `7,090` gates (`0` NOTs, `0` ODCs); and (3) balanced `K`-chunk 2D bilinear
tiling with descending-size power-of-two aligned sub-tables placing an equilateral-chord pair last (`0` addressing
gates and exact final-record trimming `eb_eq`).
