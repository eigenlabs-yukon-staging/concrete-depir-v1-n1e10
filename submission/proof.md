# 2D-Tiled K₆⁽³⁾ Block-Partitioned Degree-3 Woodruff–Yekhanin PIR (`wy-tile-3d`) at n = 10^10

> Written against `rules.md` revision 6.4, sections 2 to 8. Partitioning `n_0 = 20·m^3·b` bits across the
> `C(6, 3) = 20` triples of the complete 3-uniform hypergraph `K_6^{(3)}` (with `m = 2^t` coordinates per block
> and `b = 2^s`-bit words such that `eb = 4·m·b = r_blk·w` is an exact multiple of one 4 KiB block `w = 32768`),
> and precomputing 2D bilinear tiles over any chunk partition `G = (g_0, …, g_{K−1})` of `m` for every unordered
> pair `{p, q} ∈ C([6], 2)`, eliminates all server multiplication and block-selection MUX gates (`0` address gates,
> `0` unused bits per block) while preserving low communication `C = 6m(b + 1)` and low client work `L`. At
> `n = 10^{10}`, the single padded point `k6_t8s5_24x9_5x8` (`t = 8, s = 5, G = 24×9 + 5×8`) achieves
> `W = 826,687,488`, `S = 90,484,223,508,480`, `C = 50,688`, `L = 151,096`, `P = 178,878,461,214,720`
> (`W·C = 4.190 × 10^{13}`, `W·L = 1.249 × 10^{14}`). Every cost below is an exact closed form.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `[k] = {0, …, k − 1}`. `K_6^{(3)}` has `C(6, 3) = 20` triples
and `C(6, 2) = 15` unordered pairs; every pair `{p, q}` lies in exactly `d_2 = 4` triples `{p, q, r}`
(`r ∈ [6] \ {p, q}`), and every block `r ∈ [6]` lies in `C(5, 2) = 10` triples. Define recursively
`Dec(k) = 0` for `k ≤ 1`, `Dec(k) = Dec(⌊k/2⌋) + Dec(⌈k/2⌉) + 2^k` for `k ≥ 2`, and `GDec(1) = 2`,
`GDec(t) = GDec(⌊t/2⌋) + Dec(⌈t/2⌉) + 2^t` for `t ≥ 2`. All bit arithmetic is over F₂: `⊕` is XOR, `∧` is AND,
`∨` is OR.

## 0. The theorem

**Theorem.** Let `t ≥ 3` and `s ≥ 0` be integers satisfying `t + s ≥ 13`, put `m = 2^t`, `b = 2^s`,
`eb = 4·m·b`, and `r_blk = eb / w = 2^{t + s − 13} ≥ 1`. Let `G = (g_0, …, g_{K−1})` be any tuple of `K ≥ 1`
positive integers with `Σ_{c=0}^{K−1} g_c = m`, and put `Q_G = Σ_{c=0}^{K−1} 2^{g_c}`. There is a two-server PIR
scheme for databases of `n_0 = 20·m^3·b` bits, with perfect correctness (`ε_c = 0`) and perfect one-server privacy
(`ε_p = 0`), whose circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `15 · Q_G^2 · eb = 60 · m · b · Q_G^2` |
| `R_j` (read nodes) | `15 · K^2 · r_blk` |
| `B_j` (distinct blocks read) | `15 · K^2 · r_blk` |
| `U_j` (distinct stored bits used) | `15 · K^2 · eb = R_j · w` |
| `G_A,j` (answer gates) | `6 · (10·K^2 − 1) · m · b` |
| `G_P,j` (preprocessing gates) | `60 · m · b · (Q_G − K − m) · (Q_G − K)` |
| `C_q,j`, `C_a,j` (message lengths) | `6·m`, `6·m·b` |

and, for the client,

    G_Q = 87 + 15·t + 6·GDec(t) + 6·m,
    G_R = 18·m·b + 2·b − 3.

Hence the scored costs of a native point are

    W = w · 15·K^2·r_blk + 6·(10·K^2 − 1)·m·b = 15·K^2·eb + 6·(10·K^2 − 1)·m·b,
    S = 15 · Q_G^2 · eb,
    C = 6·m·(b + 1),
    L = 87 + 15·t + 6·GDec(t) + 6·m + 18·m·b + 2·b − 3,
    P = 60 · m · b · (Q_G^2 + (Q_G − K − m) · (Q_G − K)),

with error bounds `ε_c = ε_p = 0` (`perfect`).

**Corollary (Headline padded candidate `k6_t8s5_24x9_5x8` at `n = 10^{10}`).** Setting `t = 8` (`m = 256`),
`s = 5` (`b = 32`, `eb = 4·256·32 = 32,768 = w`, `r_blk = 1`), and `G = (9^{24}, 8^5)` (`K = 29`,
`Q_G = 24·512 + 5·256 = 13,568`) gives `n_0 = 20·256^3·32 = 10,737,418,240 ≥ 10^{10}`, `GDec(8) = 306`, and
padding to `n = 10^{10}` per `rules.md` §5.1 satisfies `5·10^9 ≤ S ≤ 10^{14}`, has perfect correctness and
perfect privacy, and achieves exact scored costs:

    W = 826,687,488,
    S = 90,484,223,508,480,
    C = 50,688,
    L = 151,096,
    P = 178,878,461,214,720.

## 1. The scheme

**Fixed ordering of `K_6^{(3)}`.** Order the `20` triples `TRIPLES_6` of `[6]` lexicographically and permute them
by the coprime stride `3` (`gcd(3, 20) = 1`): `E_e = TRIPLES_6[(3·e) mod 20] = (a_e < b_e < c_e)` for `e ∈ [20]`.

**Index.** Since `n_0 = 20·2^{3t + s}`, the index `i ∈ [n_0]` arrives as `3t + s + 5` binary wires (LSB first):
- `u = i[0 .. s − 1] ∈ [b]` (bit position within a `b`-bit word, `0` gates),
- `x_3 = i[s .. s + t − 1]`, `x_2 = i[s + t .. s + 2t − 1]`, `x_1 = i[s + 2t .. s + 3t − 1] ∈ [m]` (`0` gates),
- `e = i[s + 3t .. s + 3t + 4] ∈ [20]` (triple index `E_e = (a_e, b_e, c_e)`, `0` gates).

**Multilinear degree-3 polynomials.** View the database `x ∈ {0, 1}^{n_0}` as `b` parallel databases
`D^{(j)}_{E_e}[x_1, x_2, x_3] = x_{(((e·m + x_1)·m + x_2)·m + x_3)·b + j}` (`j ∈ [b]`). For each `j ∈ [b]`, define
the homogeneous degree-3 multilinear polynomial over `6m` variables `v = (v_0, …, v_5) ∈ ({0, 1}^m)^6`:

    F_j(v) = ⊕_{e ∈ [20]} ⊕_{x_1, x_2, x_3 ∈ [m]} D^{(j)}_{E_e}[x_1, x_2, x_3] · v_{a_e, x_1} · v_{b_e, x_2} · v_{c_e, x_3}.

Its partial derivative with respect to `v_{r, x}` (`r ∈ [6]`, `x ∈ [m]`) is

    ∂F_j / ∂v_{r, x} (v) = ⊕_{{p, q} ⊂ [6] \ {r}} ⊕_{y, z ∈ [m]} D^{(j)}_{\{p, q, r\}}[x, y, z] · v_{p, y} · v_{q, z},

where `D^{(j)}_{\{p, q, r\}}[x, y, z]` places `(x, y, z)` into the sorted positions of `(r, p, q)`.

**2D-tiled stored structure and layout (both servers identical).** Partition `[m]` into `K` contiguous chunks
`I_0, …, I_{K−1}` of lengths `g_0, …, g_{K−1}` (`Σ g_c = m`). For each unordered pair `{p, q} ∈ C([6], 2)`
(`15` pairs, `p < q`) and each tile `(c_1, c_2) ∈ [K]^2`, let `r_0 < r_1 < r_2 < r_3` be the `4` blocks in
`[6] \ {p, q}`. For each `(y, z) ∈ [g_{c_1}] × [g_{c_2}]`, pack the `4·m·b = eb` database bits
`{D^{(j)}_{\{p, q, r_α\}}[x, o_{c_1} + y, o_{c_2} + z] : α ∈ [4], x ∈ [m], j ∈ [b]}` into one `eb`-bit vector
`M_{p, q, c_1, c_2}[y, z]`, and precompute the `2^{g_{c_1} + g_{c_2}}` bilinear combinations:

    T_{p, q, c_1, c_2}[u_1, u_2] = ⊕_{y ∈ [g_{c_1}]} ⊕_{z ∈ [g_{c_2}]} u_{1, y} · u_{2, z} · M_{p, q, c_1, c_2}[y, z] ∈ {0, 1}^{eb}.

Since `eb = r_blk·w` (`r_blk = 2^{t + s − 13}`), each entry `T_{p, q, c_1, c_2}[u_1, u_2]` occupies **exactly
`r_blk` aligned 4 KiB blocks** with zero unused bits! Lay out all `15·K^2` tile tables contiguously at fixed
block base addresses `base(p, q, c_1, c_2)`, with entry `(u_1, u_2)` placed at block offset
`(int(u_1 ‖ u_2)) · r_blk` (`r_blk` consecutive blocks). Total storage per server is

    S_j = 15 · ( Σ_{c_1, c_2 ∈ [K]} 2^{g_{c_1} + g_{c_2}} ) · eb = 15 · Q_G^2 · eb.

**Query.** From `(e, x_1, x_2, x_3)`, the client computes the `6m`-bit weight-3 indicator vector `ind` having `1`
exclusively at `(a_e, x_1), (b_e, x_2), (c_e, x_3)` (§4.2), draws `6m` independent uniform coins `q_1 ∈ {0, 1}^{6m}`,
sends `q_1` to Server 1 and `q_2 = q_1 ⊕ ind` to Server 2, and retains `(ind, u)` as client state.

**Answer.** Server `j ∈ {1, 2}` receives `q_j = (v_0, …, v_5) ∈ ({0, 1}^m)^6`. For each of the `15` pairs `{p, q}`
and each of the `K^2` tiles `(c_1, c_2)`, letting `u_1 = v_p[I_{c_1}] ∈ {0, 1}^{g_{c_1}}` and
`u_2 = v_q[I_{c_2}] ∈ {0, 1}^{g_{c_2}}`, it issues `r_blk` read nodes at offset `(int(u_1 ‖ u_2))·r_blk` (pure
wiring since `r_blk = 2^{t + s − 13}`) plus hard-wired constant base `base(p, q, c_1, c_2) + h` (`h ∈ [r_blk]`),
fetching `T_{p, q, c_1, c_2}[u_1, u_2]` (`eb = 4mb` bits, `0` address gates). For each block `r ∈ [6]`, Server `j`
XORs the `10·K^2` fetched `(m·b)`-bit slices belonging to `r` (across the `10` pairs `{p, q} ⊂ [6] \ {r}` and `K^2`
tiles) to produce `∇F_j(q_j)[r, :, :]` and outputs all `6mb` gradient bits as `a_j`.

**Reconstruct.** From `(ind, u)` and `(a_1, a_2) ∈ {0, 1}^{6mb} × {0, 1}^{6mb}`, the client computes
`acc[j] = ⊕_{p ∈ [6], x ∈ [m]} (ind[p, x] ∧ (a_1[p, x, j] ⊕ a_2[p, x, j]))` for each `j ∈ [b]`, and outputs
`out = acc[u]` via `M(b, 1)`.

## 2. Correctness

Fix any database `x`, any index `i` (giving `E_e = (a, b, c)`, `(x_1, x_2, x_3)`, word bit `u`), and any coins `q_1`.
For every server `j ∈ {1, 2}`, every block `r ∈ [6]`, `x ∈ [m]`, and `k ∈ [b]`, summing `T_{p, q, c_1, c_2}[u_1, u_2]`
over all `10` pairs `{p, q} ⊂ [6] \ {r}` and all `(c_1, c_2) ∈ [K]^2` partitions `[m] × [m]` cleanly across chunks
`I_{c_1} × I_{c_2}` and hence equals `∂F_k / ∂v_{r, x} (q_j)` identically.

Let `∂_1, ∂_2, ∂_3` denote partial derivatives with respect to `v_{a, x_1}, v_{b, x_2}, v_{c, x_3}`. Because `F_k`
is multilinear of degree 3 and `q_2 = q_1 ⊕ e_{a, x_1} ⊕ e_{b, x_2} ⊕ e_{c, x_3}`:
- `∂_1 F_k(q_1) ⊕ ∂_1 F_k(q_2) = ∂_1 ∂_2 F_k(q_1) ⊕ ∂_1 ∂_3 F_k(q_1) ⊕ ∂_1 ∂_2 ∂_3 F_k`,
- `∂_2 F_k(q_1) ⊕ ∂_2 F_k(q_2) = ∂_1 ∂_2 F_k(q_1) ⊕ ∂_2 ∂_3 F_k(q_1) ⊕ ∂_1 ∂_2 ∂_3 F_k`,
- `∂_3 F_k(q_1) ⊕ ∂_3 F_k(q_2) = ∂_1 ∂_3 F_k(q_1) ⊕ ∂_2 ∂_3 F_k(q_1) ⊕ ∂_1 ∂_2 ∂_3 F_k`.

Since `ind` has `1` exclusively at `(a, x_1), (b, x_2), (c, x_3)`, `acc[k]` equals the XOR of these three lines.
Each second derivative appears twice and cancels over F₂, while `∂_1 ∂_2 ∂_3 F_k` appears three times (`3 ≡ 1 mod 2`),
leaving `acc[k] = ∂_1 ∂_2 ∂_3 F_k = D^{(k)}_{E_e}[x_1, x_2, x_3]`. Finally `M(b, 1)(acc, u)` outputs
`acc[u] = D^{(u)}_{E_e}[x_1, x_2, x_3] = x_i`. Correctness is **perfect** (`ε_c = 0`). ∎

## 3. Privacy

`DS_j` depends only on `x`, and `Answer_j` uses no server coins. For every fixed index `i` (hence fixed `ind`),
`q_1` is uniform on `{0, 1}^{6m}`, and `q_2 = q_1 ⊕ ind` is a bijection on `{0, 1}^{6m}` and therefore uniform on
`{0, 1}^{6m}`. Privacy is **perfect** (`ε_p = 0`). ∎

## 4. Circuits, exact gate counts, and §5 no-padding proof

### 4.1 Preprocessing: `G_P,j = 60 · m · b · (Q_G − K − m) · (Q_G − K)`, `S_j = 15 · Q_G^2 · eb`

Crucially, within each triple `E_e = (a < b < c) ∈ K_6^{(3)}` and word bit `j ∈ [b]`, the three pair tables
`T_{a, b}`, `T_{a, c}`, and `T_{b, c}` share the 1D line sums (where one chunk mask has weight `1` and the other has
weight `≥ 2`). To avoid computing any shared 1D line sum twice, `build_preprocess_triple` builds `Preprocess_j`
independently per `(E_e, j)` (whose `m^3` raw database bits `D^{(j)}_{E_e}[x, y, z]` are completely disjoint across
all `20·b` pairs `(E_e, j)`) in two global stages:
1. **Shared Stage 1 (all 1D chunk-subset line sums computed once):**
   - Along `a`: for every chunk `c_1 ∈ [K]`, mask `u_1 ∈ [1, 2^{g_{c_1}})` with `|u_1| ≥ 2`, and `(y, z) ∈ [m]^2`,
     `L_a[c_1, u_1, y, z] = L_a[c_1, u_1 \ {lsb}, y, z] ⊕ D[o_{c_1} + lsb, y, z]` (`m^2·(Q_G − K − m)` XOR gates).
   - Symmetrically along `b` (`L_b[c_2, x, u_2, z]`) and along `c` (`L_c[c_3, x, y, u_3]`): `m^2·(Q_G − K − m)`
     XOR gates each.
   Total Stage 1 gates per `(E_e, j)`: `3·m^2·(Q_G − K − m)`. Each Stage-1 wire directly supplies the stored entries
   where the complementary axis mask has weight `1` across both pair tables containing that axis.
2. **Disjoint Stage 2 (all 2D chunk-subset plane sums with `|u_1| ≥ 2` and `|u_2| ≥ 2`):**
   - Pair `(a, b)`: for every `(c_1, c_2) ∈ [K]^2`, `|u_1| ≥ 2`, `|u_2| ≥ 2`, and `z ∈ [m]`,
     `S_{a, b}[c_1, c_2, u_1, u_2, z] = S_{a, b}[c_1, c_2, u_1 \ {lsb}, u_2, z] ⊕ L_b[c_2, o_{c_1} + lsb, u_2, z]`
     (reusing `L_b` when `|u_1 \ {lsb}| = 1`): exact `m·(Q_G − K − m)^2` XOR gates.
   - Symmetrically for pairs `(a, c)` and `(b, c)`: `m·(Q_G − K − m)^2` XOR gates each.
   Total Stage 2 gates per `(E_e, j)`: `3·m·(Q_G − K − m)^2`. Entries with `u_1 = 0` or `u_2 = 0` are constant `0`
   (`0` gates), and entries with `|u_1| = |u_2| = 1` are raw database bits (`0` gates).

Summing Stage 1 + Stage 2 across all `20·b` disjoint `(E_e, j)` slices yields exact

    G_P,j = 20·b · (3·m^2·(Q_G − K − m) + 3·m·(Q_G − K − m)^2) = 60 · m · b · (Q_G − K − m) · (Q_G − K).

**Global §5 kind-3 irredundancy of `Preprocess_j`:** Every gate in `Preprocess_j` is a pure XOR computing the parity
of a non-empty Cartesian product `U_a × U_b × U_c ⊆ [m]^3` (within a unique `(E_e, j)` slice, with at least one
`|U_k| ≥ 2` and at least one `|U_k| = 1`, hence `|U_a × U_b × U_c| ≥ 2`) of raw database inputs `D^{(j)}_{E_e}`, and
every gate's output is directly stored as an output bit of `DS_j` (Stage-1 gates into `|u_other| = 1` entries;
Stage-2 gates into `|u_1|, |u_2| ≥ 2` entries). Because distinct triples/word-bits `(E_e, j)` use disjoint raw
inputs, and within one `(E_e, j)` a non-empty Cartesian product `U_a × U_b × U_c` uniquely determines `(U_a, U_b, U_c)`,
**every single wire (input or gate) in `Preprocess_j` has a strictly distinct non-empty support over `x`**! Two
distinct non-empty linear forms over F₂ are never equal nor complementary (nor constant), so zero gates in
`Preprocess_j` can be replaced by a constant or any other wire (or its negation), and zero gate merges occur
(`costs.small_case_test()` mechanically asserts exact support uniqueness across the full triple circuit on
`G = (2, 2)` and `G = (3, 1)`).

Every stored block `(p, q, c_1, c_2, u_1, u_2, h)` is read with positive probability `2^{-(g_{c_1} + g_{c_2})} > 0`
on honest uniform queries `q_j` and every one of its `w` bits feeds the server XOR tree (`U_j = R_j·w`), so zero
stored bits are padding (§5 kind 1).

### 4.2 Query: `G_Q = 87 + 15·t + 6·GDec(t) + 6·m`

`build_query(t)` builds four stages with zero standalone NOT gates and zero gate merges:
1. **`Selector_{6, 20}` (`85` gates, `t`-independent):** decodes `e ∈ [20]` via range-aware `build_dec_range(ew, 20)`
   (`36` gates: `build_dec_range(16)` uses `4 + 8 + 16 = 28` gates, plus `2·4 = 8` gates for `r = 4` combining
   `e_4` with `low[0..3]`), followed by six balanced OR-trees over the `10` active triples per block under stride `3`
   (`6·9 = 54` raw OR gates minus `5` shared pairwise sub-ORs = `49` distinct OR gates), totaling exact `36 + 49 = 85`
   gates, fixed and `t`-independent for every `t ≥ 2`.
2. **Active-derived coordinate muxing (`2 + 15·t` gates):**
   - For `p = 0`: `coord[0] = x_1` (`0` gates).
   - For `p = 1`: when `active[1] = 1`, block `1` is 2nd iff `active[0] = 1`, so `coord[1] = x_1 ⊕ (active[0] ∧ d_{12})` (`2t` gates).
   - For `p = 2`: when `active[2] = 1`, block `2` is 3rd iff `E_e = (0, 1, 2)` (reusing existing wire `oh[idx(0, 1, 2)]`, `0` gates!) and 2nd iff `e2_2 = active[0] ⊕ active[1]` (`1` gate), so `coord[2] = x_1 ⊕ (e2_2 ∧ d_{12}) ⊕ (oh[idx(0, 1, 2)] ∧ d_{13})` (`4t` gates).
   - Symmetrically for `p = 3`: `e2_3 = active[4] ⊕ active[5]` (`1` gate), `e1_3 = oh[idx(3, 4, 5)]` (`0` gates), `coord[3] = x_3 ⊕ (e2_3 ∧ d_{23}) ⊕ (e1_3 ∧ d_{13})` (`4t` gates).
   - For `p = 4`: `coord[4] = x_3 ⊕ (active[5] ∧ d_{23})` (`2t` gates).
   - For `p = 5`: `coord[5] = x_3` (`0` gates).
   Together with `d_{12}, d_{13}, d_{23}` (`3t` gates), this stage uses exact `2 + 15·t` gates.
3. **Six gated power-of-two decoders `build_gated_dec_pow2(active[p], coords[p])` (`6·GDec(t)` gates):** pushes
   `active[p]` into the smaller half `a = ⌊t/2⌋` recursively, using `GDec(t)` gates per block (with `GDec(1) = 2`,
   `GDec(t) = GDec(⌊t/2⌋) + Dec(⌈t/2⌉) + 2^t`), yielding exact `6·GDec(t)` gates and zero merges across blocks.
4. **Query masking (`6·m` gates):** `q_2 = q_1 ⊕ ind` (`6·m` XOR gates).

Total: `G_Q = 87 + 15·t + 6·GDec(t) + 6·m` gates.

**Whole-range §5 kind-3 irredundancy of `Query(t)`:**
- `Query_ind(t = 2)` (`153` gates) is exhaustively verified in `costs.small_case_test()` over all `20 · 4^3 = 1,280`
  valid index vectors to have **0** global non-descendant existing-wire replacements (and `0` `odc_scan` findings),
  which directly certifies all `85` gates of the `t`-independent `Selector_{6, 20}` plus `e2_2, e2_3` and the
  bit-independent coordinate mux structure for every `t ≥ 2` (each coordinate bit `j ∈ [t]` operates on independent
  variables `(x_{1, j}, x_{2, j}, x_{3, j})`, and every gate of `GatedDec(2^t)` computes a distinct conjunction
  `active[p] ∧ [coord[p]_S = α]` or `[coord[p]_S = α]` observable at `ind` when `active[p] = 1`).
- Each `q_{2, k} = q_{1, k} ⊕ ind_k` depends on its own fresh uniform coin `q_{1, k}` appearing nowhere else.

### 4.3 Answer: `G_A,j = 6·(10·K^2 − 1)·m·b`, `R_j = B_j = 15·K^2·r_blk`

All `15·K^2·r_blk` read nodes target disjoint tile ranges (`B_j = R_j`, zero static duplicate reads, §5 kind 4),
with `0` address gates (`r_blk = 2^{t + s − 13}`). For each block `r ∈ [6]`, coordinate `x ∈ [m]`, and word bit
`j ∈ [b]`, XORing the `10·K^2` fetched slice bits uses `10·K^2 − 1` XOR gates, totaling `6·(10·K^2 − 1)·m·b` gates.

**Whole-range §5 kind-3 irredundancy of `Answer_j`:** Fix any gate `g = L ⊕ R` in the XOR tree for `grad[r, x, j]`,
combining disjoint nonempty tile subsets `S_L, S_R`. Choose `(p_L, q_L, c_{1, L}, c_{2, L}) ∈ S_L` and
`(p_R, q_R, c_{1, R}, c_{2, R}) ∈ S_R`, pick any `y_L ∈ I_{c_{1, L}}, z_L ∈ I_{c_{2, L}}, y_R ∈ I_{c_{1, R}}, z_R ∈ I_{c_{2, R}}`,
and consider the two database bits `b_L = D^{(j)}_{\{p_L, q_L, r\}}[x, y_L, z_L]` and `b_R = D^{(j)}_{\{p_R, q_R, r\}}[x, y_R, z_R]`
(all other database bits `0`). Set query `q_j` to `1` on every coordinate **except** `q_{j, r}[x] = 0`. Then:
- `L = b_L` and `R = b_R` independently realize all `4` pairs in `{0, 1}^2`, directly determining `grad[r, x, j]`.
- Because `q_{j, r}[x] = 0`, every monomial involving `b_L` or `b_R` in every other block `r' ≠ r` is multiplied by
  `q_{j, r}[x] = 0`, and neither `b_L` nor `b_R` enters any `(r, x', j') ≠ (r, x, j)`. Thus **every** non-descendant
  wire outside `g`'s own subtree is identically `0` on all 4 assignments, while every wire strictly inside `L` (resp.
  `R`) is independent of `b_R` (resp. `b_L`). Hence no constant or non-descendant wire (or negation) can replace `g`.

### 4.4 Reconstruct: `G_R = 18·m·b + 2·b − 3`

`build_reconstruct` uses `6mb` XOR gates (`D[p, x, j] = a_1[p, x, j] ⊕ a_2[p, x, j]`), `6mb` AND gates
(`M[p, x, j] = ind[p, x] ∧ D[p, x, j]`), `(6m − 1)b` XOR gates (`acc[j] = ⊕_{p, x} M[p, x, j]`), and `3(b − 1)`
gates for `M(b, 1)(acc, u)`, totaling exact `18·m·b + 2·b − 3` gates with zero merges and zero standalone NOTs.

**Honest-execution §5 kind-3 irredundancy of `Reconstruct`:** Fix `u = j` so `acc[j] = out`.
- *`D[p, x, j]` and `M[p, x, j]`:* Pick any triple `E_e = {p, q, r}` with `(x_p, x_q, x_r) = (x, 0, 0)` (so
  `ind[p, x] = 1`). Using the two distinct monomials `b_1 = D^{(j)}_{\{p, q, r\}}[x, 0, 0]` and
  `b_2 = D^{(j)}_{\{p, q, r\}}[x, 1, 1]` (`m ≥ 4 ≥ 2`) with `q_{1, q}[1] = q_{1, r}[1] = 1` and all other bits of
  `q_1` set to `0` gives `a_1[p, x, j] = b_2` and `a_2[p, x, j] = b_1 ⊕ b_2`, realizing all `4` pairs
  `(a_1[p, x, j], a_2[p, x, j]) ∈ {0, 1}^2` on honest executions with `ind[p, x] = 1`. For `ind[p, x] = 0`,
  choosing any triple `E_{e'} = {a, c, d}` not containing `p` gives `D = 0` on `x = 0` and `D = 1` on `q_1 = 0`
  with single monomial `D^{(j)}_{\{p, a, c\}}[x, x_a, x_c] = 1` (`a_1[p, x, j] = 0, a_2[p, x, j] = 1`), realizing
  all `4` pairs `(ind[p, x], D[p, x, j]) ∈ {0, 1}^2`.
- *Accumulator `acc[j]^{(k)} = acc[j]^{(k − 1)} ⊕ M[p_k, x_k, j]` (`k ≥ 1`):* `(0, 0)` occurs on `x = 0`. For
  `(1, 0)`, activate a triple containing `(p_0, x_0)` (`p_0 = 0, x_0 = 0`) not containing `(p_k, x_k)` with `q_1 = 0`
  and a single monomial turning on `M[0, 0, j] = 1` (and only one other block after `p_k`, or two blocks `(p_a, p_b)`
  after `k`, leaving `acc^{(k−1)} = 1, M_k = 0`). For `(0, 1)`, activate a triple containing `(p_k, x_k)` with `q_1 = 0`
  and its target monomial: if `p_k = 0` (`x_k ≥ 1`), both other blocks lie after `k` so `acc^{(k−1)} = 0, M_k = 1`;
  if `p_k ∈ {1, …, 4}`, pick two other blocks strictly greater than `p_k` (for `p_k ≤ 3`) or pick `q < p_k < r` with
  monomial `D_{\{p_k, q, r\}}[x_k, 1, 0] = 1` (`x_q = 0, x_r = 0, q_{1, q}[1] = 1`) giving `M[p_k, x_k] = M[r, 0] = 1`
  and `M[q, 0] = 0` (`acc^{(k−1)} = 0, M_k = 1`); if `p_k = 5`, take triple `{0, 1, 5}` with its target monomial so
  `M[0, 0] = M[1, 0] = 1 ⇒ acc^{(k−1)} = 1 ⊕ 1 = 0, M_k = 1`. In all cases `{(0, 0), (1, 0), (0, 1)}` occur on
  honest executions, ruling out every replacement in `{0, 1, a, ¬a, b, ¬b}` and every non-descendant wire (which
  cannot match both `acc^{(k−1)}` and `M_k` across disjoint active blocks/coordinates).
- *`M(b, 1)`:* Since the `b` word slices are completely independent databases, `acc[0..b − 1]` ranges over all
  `{0, 1}^b` independently of `u ∈ [b]`.

## 5. Exact evaluation of headline point `k6_t8s5_24x9_5x8` at `n = 10^{10}` (`pad`, `rules.md` §5.1)

Set `t = 8` (`m = 256`), `s = 5` (`b = 32`), `eb = 4·256·32 = 32,768 = w` (`r_blk = 1`), `G = (9^{24}, 8^5)`
(`K = 29`, `Q_G = 24·512 + 5·256 = 13,568`):
- `n_0 = 20 · 256^3 · 32 = 10,737,418,240 ≥ 10^{10}` (`pad` applies directly).
- `S = 15 · 13,568^2 · 32,768 = 90,484,223,508,480` (`5·10^9 ≤ S ≤ 10^{14}`).
- `R = B = 15 · 29^2 · 1 = 12,615`, `U = 12,615 · 32,768 = 413,368,320`.
- `G_A = 6 · (10·29^2 − 1) · 256 · 32 = 6 · 8,409 · 8,192 = 413,319,168`.
- `W = 32,768 · 12,615 + 413,319,168 = 826,687,488`.
- `C_q = 6 · 256 = 1,536`, `C_a = 6 · 256 · 32 = 49,152`, `C = 1,536 + 49,152 = 50,688`.
- `GDec(8) = GDec(4) + Dec(4) + 256 = (GDec(2) + Dec(2) + 16) + 24 + 256 = (6 + 4 + 16) + 280 = 306`.
- `G_Q = 87 + 15·8 + 6·306 + 6·256 = 87 + 120 + 1,836 + 1,536 = 3,579`.
- `G_R = 18 · 256 · 32 + 2·32 − 3 = 147,456 + 61 = 147,517`.
- `L = 3,579 + 147,517 = 151,096`.
- `G_P = 60 · 256 · 32 · (13,568 − 29 − 256) · (13,568 − 29) = 88,394,237,706,240`.
- `P = S + G_P = 178,878,461,214,720`.

## 6. Native points

`costs.py` declares headline `k6_t8s5_24x9_5x8` (`G = 24×9 + 5×8`, `W = 826,687,488`, `S = 90.49T`) and
`k6_t8s5_32x8` (`G = 32×8`, `W = 1,006,583,808`, `S = 32.99T`), with no direct sums nominated.

## 7. Relation to published work

- **Source.** Builds on Woodruff–Yekhanin's degree-3 two-server PIR over F₂ (2005), our accepted block-partitioned
  `wy-block-3` (`a4b67911`), and Beimel–Ishai–Malkin's server-preprocessing trade-off (CRYPTO 2000).
- **What is new here.** Combining the complete 3-uniform hypergraph `K_6^{(3)}` (`d_2 = 4`) with `b = 32`-bit
  words makes every bilinear tile output vector have exact length `eb = 4·256·32 = 32,768` bits (one exact 4 KiB
  block: zero server MUX gates, zero address gates, zero unused bits), while 2D bilinear tiling over mixed `9/8`-bit
  chunks (`G = 24×9 + 5×8`) cuts server work by `60.6×` below `wy-block-3` (`826.7M` vs `50.11B`) and reduces both
  `W·C` (`4.190 × 10^{13}` vs `4.362 × 10^{14}`) and `W·L` (`1.249 × 10^{14}` vs `1.295 × 10^{15}`) by **`10.4×`**!
