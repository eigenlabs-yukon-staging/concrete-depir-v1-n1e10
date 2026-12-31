# Flexible 2D-Tiled Complete `K_B^(3)` Woodruff–Yekhanin Two-Server PIR (`wy-kb3-tile-flex`) at n = 10^10

> Written against `rules.md` revision 6.4, sections 2 to 8. This scheme generalizes our 2D bilinear chunk-tiled
> complete-hypergraph `K_B^(3)` Woodruff–Yekhanin two-server PIR architecture (`wy-kb3-tile`) to arbitrary
> Fermat-factor block sizes `m = 2^{s_m} · d_m ≥ 4` and word sizes `b = 2^{s_b} · d_b ≥ 1` (`d_m, d_b ∈ {1} ∪ {2^k + 1 : k ≥ 1}`),
> balanced `K`-chunk partitioning with unequal widths `(g_hi, g_lo)` (`g_hi = ⌊m/K⌋ + 1, g_lo = ⌊m/K⌋ ≥ 2`), and a
> descending-size power-of-two aligned sub-table layout with `0` addressing gates. Every cost below is exact for the
> circuits constructed in `costs.py`.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` outside `0 ≤ b ≤ a`).
`[N] = {0, …, N − 1}`. All bit arithmetic is over F₂: `⊕` is XOR, `∧` is AND, `∨` is OR. A **Fermat-factor integer**
is any integer `D ≥ 1` of the form `D = 2^s · d` where `s ≥ 0` and either `d = 1` or `d = 2^k + 1` (`k ≥ 1`).

## 0. The theorem

**Theorem (`wy-kb3-tile-flex`).** Let `B ≥ 8`, `m ≥ 4`, `b ≥ 1`, and `K ≥ 1` be integers such that `m` and `b` are
Fermat-factor integers (`m = 2^{s_m} · d_m`, `b = 2^{s_b} · d_b` with `d_m, d_b ∈ {1} ∪ {2^k + 1 : k ≥ 1}`), and
`g_lo = ⌊m / K⌋ ≥ 2`. Put `r_hi = m mod K`, `g_hi = g_lo + 1`, chunk widths `g_0 = … = g_{r_hi − 1} = g_hi` and
`g_{r_hi} = … = g_{K − 1} = g_lo` (summing to `m`), `Q_G = Σ_{c=0..K−1} 2^{g_c} = r_hi · 2^{g_hi} + (K − r_hi) · 2^{g_lo}`,
`H = C(B, 3)`, `P_pairs = C(B, 2)`, `eb = (B − 2)·m·b`, and `n_0 = H · m^3 · b`. Suppose

    16,384 = w / 2 < eb ≤ w = 32,768,

so every pair-table record fits inside `r_blk = 1` 4 KiB block and `2·eb > w` holds identically. Then there is a
two-server PIR scheme (`wy-kb3-tile-flex`) for databases of `n_0` bits, with perfect correctness (`ε_c = 0`) and
perfect one-server privacy (`ε_p = 0`), whose circuits have, for each server `j ∈ {1, 2}`:

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `(P_pairs · Q_G^2 − 1) · w + eb` |
| `R_j` (read nodes) | `P_pairs · K^2` |
| `B_j` (distinct blocks read) | `P_pairs · K^2` |
| `U_j` (distinct stored bits used) | `P_pairs · K^2 · eb` |
| `G_A,j` (answer gates) | `B · m · b · (C(B − 1, 2) · K^2 − 1)` |
| `G_P,j` (preprocessing gates) | `3 · H · m · b · (Q_G − K − m) · (Q_G − K)` |
| `C_q,j`, `C_a,j` (message lengths) | `B · m`, `B · m · b` |

and, for the client:

    G_Q = GQ_flex(B, m, b),
    G_R = 3 · B · m · b + 2 · b − 3,

where `GQ_flex(B, m, b)` is the exact reachable gate count of the composite `Query` circuit `build_query_flex(B, m, b)`
of §4.2 (computed exactly by `costs.py`). Specifically, `build_query_flex(B, m, b)` cascades five zero-NOT stages:
- Fermat-factor constant-divisor restoring division `build_divmod_fermat` extracting `(cw, x_1, x_2, x_3, s)` from
  `i ∈ [0, H·m^3·b)` (§4.2a),
- uniform structural colex unranking `build_unrank_state(B, 3)` (`U(B, 3)` gates, §4.2b),
- per-block coordinate routing (`(4·B − 9)·⌈log₂ m⌉` gates, §4.2c),
- `B` instances of the recursive gated one-hot decoder `build_gated_onehot_gen(m)` (each of exact reachable gate count
  `GDec_gen(m)` computed by `GDec_gen_exact(m)` in `costs.py`; when `m = 2^t`, `GDec_gen(2^t) = GDec(t)`; when
  `m = 2^k + 1` (`s_m = 0`), `GDec_gen(2^k + 1) = 2 + GDec(k)`; when `m = 2^{s_m}·(2^{k_m} + 1)` with `s_m ≥ 1`,
  `Circuit` memoization shares common ungated `Dec_pow2` sub-gates on overlapping low-order bits between the `2^{s_m+k_m}`
  and `2^{s_m}` branches, yielding `GDec_gen(m) ≤ 2 + GDec(s_m + k_m) + GDec(s_m)`, e.g., `GDec_gen(72) = 102`),
- `B · m` coin-masking XOR gates `q_2 = u ⊕ oh` (§4.2c).

Hence the scored costs of a native point are:

    W = w · P_pairs · K^2 + B · m · b · (C(B − 1, 2) · K^2 − 1),
    S = (P_pairs · Q_G^2 − 1) · w + eb,
    C = B · m · (1 + b),
    L = GQ_flex(B, m, b) + 3 · B · m · b + 2 · b − 3,
    P = S + 3 · H · m · b · (Q_G − K − m) · (Q_G − K),

with `ε_c = ε_p = 0` (`perfect`).

**Corollary (Headline point `k102_m17_b12_K2` at `n = 10^{10}`, `pad`).** Instantiating `B = 102, m = 17 (= 2^4 + 1),
b = 12 (= 4 · (2^1 + 1)), K = 2` (`r_hi = 1, g_hi = 9, g_lo = 8`, chunk widths `[9, 8]`, `Q_G = 2^9 + 2^8 = 768`,
`H = C(102, 3) = 171,700`, `P_pairs = C(102, 2) = 5,151`, `eb = 100 · 17 · 12 = 20,400 ∈ (16,384, 32,768]`) covers
`n_0 = 171,700 · 17^3 · 12 = 10,122,745,200 ≥ 10^{10}` bits, satisfies `5·10^9 ≤ S ≤ 10^{14}`, and achieves exact scored
costs at `n = 10^{10}` (`pad`, `rules.md` §5.3):

    W = 1,095,452,664,
    S = 99,555,194,425,264,
    C = 22,542,
    L = 75,239,
    P = 159,843,392,638,864,

with `W · C = 24,693,693,951,888` (`2.4694 × 10^{13}`) and `W · L = 82,420,762,986,696` (`8.2421 × 10^{13}`).

---

## 1. Scheme and storage layout

### 1.1 Multilinear polynomial on `K_B^(3)` with word length `b`

Partition the `n_0 = H · m^3 · b` database bits into `H = C(B, 3)` triples indexed by colex rank `s ∈ [H]` corresponding
to `{b_1 < b_2 < b_3} ⊆ [B]`, each holding `m^3` words of `b` bits `x_{b_1, b_2, b_3}[x_1, x_2, x_3, cw]`
(`x_1, x_2, x_3 ∈ [m]`, `cw ∈ [b]`). The query index `i ∈ [0, n_0)` is encoded in mixed radix as:

    i = (((s · m + x_3) · m + x_2) · m + x_1) · b + cw.

For each word bit `j ∈ [b]`, define the homogeneous degree-3 multilinear polynomial over `F_2` in `B · m` variables
`u = (u[p, x_p])_{p ∈ [B], x_p ∈ [m]}`:

    F_j(u) = Σ_{0 ≤ b_1 < b_2 < b_3 < B} Σ_{x_1, x_2, x_3 ∈ [m]} x_{b_1, b_2, b_3}[x_1, x_2, x_3, j] · u[b_1, x_1] · u[b_2, x_2] · u[b_3, x_3].

Its partial derivative at `(p, x_p)` for word bit `j` is:

    D[p, x_p, j](u) = ∂ F_j / ∂ u[p, x_p] (u)
                    = Σ_{0 ≤ a < bb < B; a, bb ≠ p} Σ_{x_a, x_b ∈ [m]} x_{sort(a, bb, p)}[x_a, x_b, x_p, j] · u[a, x_a] · u[bb, x_b].

### 1.2 Balanced `K`-chunk 2D tiling and descending-size aligned storage layout (`0` addressing gates, §5 kind 1)

Partition the `m` coordinates of each vertex `p ∈ [B]` into `K` disjoint contiguous chunks `ch ∈ [K]` of widths
`g_0, …, g_{K−1}` (`g_ch = g_hi = ⌊m/K⌋ + 1` for `0 ≤ ch < r_hi`, `g_ch = g_lo = ⌊m/K⌋ ≥ 2` for `r_hi ≤ ch < K`,
starting at `start(ch) = Σ_{u < ch} g_u`). Write `u[p, ch] ∈ {0, 1}^{g_ch}` for the `g_ch`-bit slice of vertex `p`'s
query vector in chunk `ch`.

For every unordered vertex pair `pi ∈ [P_pairs]` (representing `{a < bb} ⊆ [B]`) and every chunk pair
`(ca, cb) ∈ [K]^2`, define the sub-table `T[pi, ca, cb]` containing `2^{g_{ca} + g_{cb}}` records indexed by
`(v_a, v_b) ∈ {0, 1}^{g_{ca}} × {0, 1}^{g_{cb}}`. Each record stores `eb = (B − 2) · m · b` bits: for every third
vertex `p ∈ [B] \ {a, bb}`, coordinate `x_p ∈ [m]`, and word bit `j ∈ [b]`,

    T[pi, ca, cb][v_a, v_b][p, x_p, j] = ⊕_{o_a ∈ [g_{ca}], v_a[o_a] = 1} ⊕_{o_b ∈ [g_{cb}], v_b[o_b] = 1}
                                         x_{sort(a, bb, p)}[start(ca) + o_a, start(cb) + o_b, x_p, j].

(For `v_a = 0` or `v_b = 0`, the record is the all-zero `eb`-bit vector.)

**Descending-size power-of-two sub-table alignment (`0` addressing gates):**
Place all `P_pairs · K^2` sub-tables contiguously in memory in **descending order of their power-of-two record count**
`2^{g_{ca} + g_{cb}}`:
1. First, all `P_pairs · r_hi^2` sub-tables with `(g_{ca}, g_{cb}) = (g_hi, g_hi)` (each of size `2^{2 g_hi}` blocks).
   Every base offset is a multiple of `2^{2 g_hi}`.
2. Second, all `P_pairs · 2 · r_hi · (K − r_hi)` sub-tables with `{g_{ca}, g_{cb}} = {g_hi, g_lo}` (each of size
   `2^{g_hi + g_lo}` blocks). Since `2^{2 g_hi} = 2 · 2^{g_hi + g_lo}` is an exact multiple of `2^{g_hi + g_lo}`, every
   base offset in group 2 is an exact multiple of `2^{g_hi + g_lo}`.
3. Third, all `P_pairs · (K − r_hi)^2` sub-tables with `(g_{ca}, g_{cb}) = (g_lo, g_lo)` (each of size `2^{2 g_lo}`
   blocks). Since both `2^{2 g_hi}` and `2^{g_hi + g_lo}` are exact multiples of `2^{2 g_lo}`, every base offset in
   group 3 is an exact multiple of `2^{2 g_lo}`.

Total number of stored records across all sub-tables is:

    N_rec = P_pairs · Σ_{ca, cb ∈ [K]} 2^{g_{ca} + g_{cb}} = P_pairs · (Σ_{c ∈ [K]} 2^{g_c})^2 = P_pairs · Q_G^2.

Because every sub-table `(pi, ca, cb)` begins at a compile-time constant block index `base(pi, ca, cb)` divisible by
`2^{g_{ca} + g_{cb}}`, the block index of record `(v_a, v_b)` is

    blk_addr(pi, ca, cb; v_a, v_b) = base(pi, ca, cb) + (v_a << g_{cb}) + v_b
                                   = base(pi, ca, cb) | (v_a << g_{cb}) | v_b,

which is pure constant-bit-prefix wire concatenation requiring **strictly `0` addressing gates**! (Verified on every
sub-table in `costs.subtable_layout_offsets(B, m, K)` for `k102_m17_b12_K2` [20,604 sub-tables], `k152_m9_b24_K1`
[11,476 sub-tables], and `(8, 5, 3, 2)` [112 sub-tables].)

**Single-block non-packing compliance (`rules.md` §5 kind 1):**
Each record occupies `eb` bits at byte-aligned block start `idx · w` (`0 ≤ idx < N_rec − 1`), with `w − eb` alignment
padding bits separating record `idx` from record `idx + 1`; the final record `idx = N_rec − 1` stores its `eb` bits
with **zero trailing suffix**, giving exact storage

    S_j = (N_rec − 1) · w + eb = (P_pairs · Q_G^2 − 1) · w + eb.

Because `w / 2 < eb ≤ w`, we have `eb ≤ w` (so every record fits inside `r_blk = 1` 4 KiB block) and `2 · eb > w`
(so no two records can fit into one 4 KiB block; removing any single intermediate alignment gap `w − eb` would force
record `idx + 1` to straddle two blocks and increase `R_j`). Hence every storage bit is strictly necessary under
`rules.md` §5 kind 1.

---

## 2. Protocol, correctness, and privacy

- **Preprocess (`Server_1`, `Server_2` identical):** Run `build_preprocess_triple_flex` independently on each of the
  `H · b` slices `(triple, word_bit)` to generate all non-empty chunk-pair entries `T[pi, ca, cb][v_a, v_b][p, x_p, j]`,
  and lay them out in the descending-size block array of §1.2 (`v_a = 0` or `v_b = 0` entries are constant `0`, emitting
  `0` gates).
- **Query (`Client`):** Given target index `i ∈ [0, n_0)` and uniform coins `u ∈ {0, 1}^{B·m}`:
  1. Decode `i` via four cascaded Fermat-factor `divmod` steps into `(cw, x_1, x_2, x_3, s)` (`cw ∈ [b]`,
     `x_1, x_2, x_3 ∈ [m]`, `s ∈ [H]`).
  2. Unrank `s` to the colex triple `{b_1 < b_2 < b_3} ⊆ [B]` and form the weight-3 indicator `oh ∈ {0, 1}^{B·m}`
     with `oh[b_1, x_1] = oh[b_2, x_2] = oh[b_3, x_3] = 1` and all other entries `0`.
  3. Send `q_1 = u` to Server 1 and `q_2 = u ⊕ oh` to Server 2; retain client state `(oh, cw)`.
- **Answer (`Server_j` on `q_j`):** For every `(pi, ca, cb) ∈ [P_pairs] × [K]^2`, read the single 4 KiB block
  `blk_addr(pi, ca, cb; q_j[a, ca], q_j[bb, cb])` (`R_j = P_pairs · K^2` distinct blocks; every pair-chunk sub-table is
  disjoint in memory, so `B_j = R_j` and `U_j = R_j · eb` identically). For every output coordinate `(p, x_p, j)`, XOR
  together the `C(B − 1, 2) · K^2` fetched bits from all pairs `{a < bb} ⊆ [B] \ {p}` and all `(ca, cb) ∈ [K]^2`,
  producing `a_j[p, x_p, j] = D[p, x_p, j](q_j)` (`C_a,j = B · m · b` bits).
- **Reconstruct (`Client` on `(oh, cw, a_1, a_2)`):** For each word bit `j ∈ [b]`, compute
  `word[j] = ⊕_{q ∈ [B·m]} (oh[q] ∧ (a_1[q, j] ⊕ a_2[q, j]))`, then select `word[cw]` via the binary MUX tree
  `build_mux_tree_gen(word, cw)`.

**Proof of perfect correctness (`ε_c = 0`):**
Fix any `i` with decoded `(b_1 < b_2 < b_3, x_1, x_2, x_3, cw)` and write `e = oh` (`|e| = 3`, supported on
`Q = {(b_1, x_1), (b_2, x_2), (b_3, x_3)}`). For each word bit `j ∈ [b]`, restrict the degree-3 multilinear polynomial
`F_j` to the affine line `g_j(t) = F_j(u ⊕ t · e)` over `F_2`:
- `g_j(t) = c_0 + c_1 t + c_2 t^2 + c_3 t^3`, where `c_3` is the coefficient of `e_{b_1, x_1} e_{b_2, x_2} e_{b_3, x_3}`
  in `F_j(e)`, which equals `x_{b_1, b_2, b_3}[x_1, x_2, x_3, j]` because `F_j` is multilinear of degree 3 on `K_B^(3)`.
- Its formal derivative is `g'_j(t) = c_1 + 2 c_2 t + 3 c_3 t^2 ≡ c_1 + c_3 t^2 (mod 2)`, so
  `g'_j(0) ⊕ g'_j(1) = c_1 ⊕ (c_1 ⊕ c_3) = c_3 = x_{b_1, b_2, b_3}[x_1, x_2, x_3, j]`.
- By the chain rule, `g'_j(0) = ⊕_{q ∈ Q} D[q, j](u) = ⊕_{q ∈ [B·m]} oh[q] ∧ a_1[q, j]` and
  `g'_j(1) = ⊕_{q ∈ Q} D[q, j](u ⊕ e) = ⊕_{q ∈ [B·m]} oh[q] ∧ a_2[q, j]`.
- Hence `word[j] = g'_j(0) ⊕ g'_j(1) = x_{b_1, b_2, b_3}[x_1, x_2, x_3, j]` identically for all `j ∈ [b]`, and
  `build_mux_tree_gen(word, cw)` outputs `word[cw] = x_i` with `ε_c = 0`. ∎

**Proof of perfect one-server privacy (`ε_p = 0`):**
For every `i ∈ [0, n_0)`, `u` is uniform over `{0, 1}^{B·m}`, so `q_1 = u` is uniform over `{0, 1}^{B·m}`, and since
`oh` is a deterministic function of `i`, `q_2 = u ⊕ oh` is also identically uniform over `{0, 1}^{B·m}`. Thus both
server views are independent of `i` (`ε_p = 0`). ∎

---

## 3. Exact per-server quantities

Both servers execute identical circuits:
- `S_j = (P_pairs · Q_G^2 − 1) · w + eb` (§1.2).
- `R_j = B_j = P_pairs · K^2`: one read per sub-table `(pi, ca, cb)`; sub-tables occupy disjoint block ranges so all
  `R_j` reads access pairwise distinct 4 KiB blocks regardless of `q_j`.
- `U_j = P_pairs · K^2 · eb`: every fetched record supplies `eb = (B − 2)·m·b` bits, each consumed by a distinct output
  XOR accumulator in `Answer_j`; the `w − eb` alignment padding bits in each intermediate block are untouched.
- `C_q,j = B · m` bits (`q_j ∈ {0, 1}^{B·m}`), `C_a,j = B · m · b` bits (`a_j ∈ {0, 1}^{B·m·b}`).
- `G_P,j = 3 · H · m · b · (Q_G − K − m) · (Q_G − K)` (§4.1) and `G_A,j = B · m · b · (C(B − 1, 2)·K^2 − 1)` (§4.3).

---

## 4. Exact gate counts and honest-execution irredundancy (`rules.md` §5 kind 3)

All four circuits are built in the 2-input Boolean basis with **zero standalone NOT gates** (every negation is folded
into a 2-input gate truth table).

### 4.1 Preprocess: `G_P,j = 3 · H · m · b · (Q_G − K − m) · (Q_G − K)`

For each of the `H · b` independent `(triple, word_bit)` slices (`m^3` raw input bits `x[i_0, i_1, i_2]`),
`build_preprocess_triple_flex(c, x_wires, m, K)` computes all non-empty entries across the three pair orientations
`((0, 1) → 2, (0, 2) → 1, (1, 2) → 0)` in two stages using the balanced chunk widths `g_0, …, g_{K−1}`:
- **Number of non-empty chunk masks:**
  - Total non-empty `(ch, mk)` pairs (`|mk| ≥ 1`): `Σ_{ch=0}^{K−1} (2^{g_ch} − 1) = Q_G − K`.
  - Weight-1 `(ch, mk)` pairs (`|mk| = 1`): `Σ_{ch=0}^{K−1} g_ch = m` (raw singletons, `0` gates).
  - Weight-`≥ 2` `(ch, mk)` pairs (`|mk| ≥ 2`): `(Q_G − K) − m = Q_G − K − m`.
- **Stage 1 (shared 1D line sums along all 3 axes):** For each axis `d ∈ {0, 1, 2}`, each of the `m^2` slices along the
  other two axes, and each `(ch, mk)` with `|mk| ≥ 2`, compute `L_d[ch, mk] = L_d[ch, mk ⊕ lsb(mk)] ⊕ L_d[ch, lsb(mk)]`
  (`1` XOR gate). Total Stage-1 gates per `(triple, word_bit)`: `3 · m^2 · (Q_G − K − m)`.
- **Stage 2 (disjoint 2D plane sums):** For each orientation, each target coordinate `i_other ∈ [m]`, and each pair
  `((ch_u, mk_u), (ch_v, mk_v))` with `|mk_u| ≥ 1` and `|mk_v| ≥ 1`: if `|mk_u| = 1` or `|mk_v| = 1`, wire directly to
  Stage 1 (`0` gates); if BOTH `|mk_u| ≥ 2` and `|mk_v| ≥ 2`, emit `1` XOR gate `T[mk_u, mk_v] = T[mk_u, mk_v ⊕ lsb] ⊕
  T[mk_u, lsb]`. Total Stage-2 gates per `(triple, word_bit)`: `3 · m · (Q_G − K − m)^2`.

Summing Stages 1 and 2 across all `H · b` disjoint `(triple, word_bit)` slices gives:

    G_P,j = H · b · (3 · m^2 · (Q_G − K − m) + 3 · m · (Q_G − K − m)^2)
          = 3 · H · m · b · (Q_G − K − m) · (Q_G − K).

**Global §5 kind-3 irredundancy:** Every wire (input or gate) in `build_preprocess_triple_flex` computes the XOR of a
strictly distinct non-empty Cartesian product `U_0 × U_1 × U_2 ⊆ [m]^3` of independent database bits `x`: inputs have
`(|U_0|, |U_1|, |U_2|) = (1, 1, 1)`, Stage-1 gates have one axis of size `≥ 2` and two of size `1`, and Stage-2 gates
have two axes of size `≥ 2` and one of size `1`. Across distinct `(triple, word_bit)` slices, variable sets are
pairwise disjoint. Hence no two wires anywhere in `Preprocess_j` compute the same or complementary Boolean function on
all databases `x ∈ {0, 1}^{n_0}` (mechanically verified on `(m = 5, K = 2 [3, 2])` and `(m = 6, K = 2 [3, 3])` in
`costs.small_case_test()`).

### 4.2 Query: `G_Q = GQ_flex(B, m, b)`

`build_query_flex(B, m, b)` receives the `⌈log₂ n_0⌉` index wires `i` (LSB first) and `B · m` uniform coin wires `u`,
and executes five sequential stages:

#### §4.2a Stage 0: Zero-ODC Fermat-factor constant-divisor mixed-radix decoding (`build_divmod_fermat`)

Starting with `cur = i` (`max_cur = n_0 − 1 = H · m^3 · b − 1`), four calls to `build_divmod_fermat` extract `cw`
(mod `b`), `x_1` (mod `m`), `x_2` (mod `m`), and `(s, x_3)` (divmod `m`), leaving `s ∈ [0, H)` of exact width
`⌈log₂ H⌉`. For any Fermat-factor divisor `D = 2^s · d_odd`:
- The bottom `s` wires of `cur` are sliced directly as the low `s` bits of the remainder (`0` gates).
- If `d_odd = 1` (power of two), the top wires are the quotient (`0` gates).
- Otherwise `d_odd = 2^k + 1` (`k ≥ 1`), and `build_divmod_2kp1(c, hi_lits, k, max_x >> s)` performs MSB-first restoring
  division for `j = n − 1` down to `0`, maintaining `rem_lits` and its exact upper bound `hi_rem`:
  1. Form `cand = (rem << 1) | x_j` with exact upper bound `hi_cand = min(2 · hi_rem + 1, max_x >> j)` and width
     `w_c = bit_length(hi_cand)`.
  2. **Skip (`hi_cand < D`):** `q_j = 0` identically (omitted); set `rem ← cand`, `hi_rem ← hi_cand` (`0` gates).
  3. **Exact monotone comparator `q_j = [cand ≥ 2^k + 1]` (`D ≤ hi_cand ≤ 2·D − 1 = 2^{k+1} + 1`):**
     - If `hi_cand < 2^{k+1}` (*narrow*): when `c_k = 1`, `cand − 2^k ≤ hi_cand − 2^k`, so only bits
       `0, …, m_lo − 1` (where `m_lo = bit_length(hi_cand − 2^k)`) can be `1`. Thus
       `q_j = c_k ∧ (c_0 ∨ c_1 ∨ … ∨ c_{m_lo − 1})`.
     - If `hi_cand ≥ 2^{k+1}` (*wide*): `q_j = c_{k+1} ∨ (c_k ∧ (c_0 ∨ … ∨ c_{k − 1}))`.
  4. **Exact zero-ODC conditional subtraction `new_rem = cand − q_j · (2^k + 1)`:**
     - **Boundary (`hi_cand = D`):** `q_j = 1 ⇔ cand = 2^k + 1`, in which case `new_rem = 0`. Thus
       `r_0 = c_0 ∧ ¬q_j`, `r_i = c_i` for `1 ≤ i < k`, and `r_k = c_k ∧ ¬q_j`.
     - **`k = 1` (`D = 3`, `hi_cand > 3`):** `r_0 = c_0 ⊕ q_j`, `r_1 = c_1 ⊕ (c_0 ∧ q_j)`.
       *Check:* For `q_j = 0`, `r = c`; for `q_j = 1` (`cand ∈ {3, 4, 5}`):
       `3 (011) → 0 (00)` (`r_1 = 1 ⊕ 1 = 0`), `4 (100) → 1 (01)` (`r_1 = 0 ⊕ 0 = 0`),
       `5 (101) → 2 (10)` (`r_1 = 0 ⊕ 1 = 1`). Exact!
     - **`k ≥ 2` (`hi_cand > D`):** Subtracting `q_j · (2^k + 1)` yields `r_0 = c_0 ⊕ q_j`, ripple borrows
       `b_1 = (¬c_0) ∧ q_j` and `b_{i+1} = (¬c_i) ∧ b_i` (`1 ≤ i < k`), `r_i = c_i ⊕ b_i` (`1 ≤ i < k`), and exact top
       bit `r_k = c_k ⊕ q_j ⊕ b_k`, with two exact borrow-pruning identities:
       - *(i) Narrow borrow bound:* `b_i = 1` holds iff `q_j = 1` and `c_0 = … = c_{i−1} = 0`, which requires
         `cand ≥ 2^k + 2^i`. When `hi_cand < 2^{k+1}`, `2^k + 2^i ≤ hi_cand ⇔ i ≤ m_lo − 1`; thus for every
         `i ≥ m_lo`, `b_i ≡ 0` identically and `r_i = c_i` (`0` gates).
       - *(ii) Fermat-step top-borrow elimination (`j > 0`, `k ≥ 2`):* `b_k = 1` holds iff `q_j = 1` and
         `c_0 = … = c_{k−1} = 0`, which inside `[0, 2^{k+1} + 1]` occurs **solely at `cand = 2^{k+1}`**, where exact
         `new_rem = 2^k − 1` has `r_0 = … = r_{k−1} = 1` and `r_k = 0`. If `j > 0` (non-final step) and we omit `b_k`
         (setting `r_k = c_k ⊕ q_j`), then at `cand = 2^{k+1}` we instead output `r_k = 1` while `r_0 = … = r_{k−1} = 1`.
         At the very next step `j − 1`, the shifted candidate has `c'_1 = … = c'_k = 1` (`≥ 2^{k+1} − 2 ≥ 2^k + 1 = D`
         since `k ≥ 2`!), so `q'_{j−1} = 1` holds **independently of `c'_{k+1} = r_k`**, and the subtraction formula for
         `new_rem'` reads ONLY `c'_0, …, c'_k` (never `c'_{k+1}`)! Hence omitting `b_k` at every non-final step `j > 0`
         preserves exact `q` and exact final `rem` for all `0 ≤ X ≤ max_x`, while eliminating the observability don't-care
         at `b_k` (`need_bk = (j == 0) ∧ (hi_cand ≥ 2^{k+1})`).

*Irredundancy of `build_divmod_2kp1`:* Because `X` ranges over the full contiguous interval `[0, max_x]`, at every active
step `j` every candidate value in `[0, hi_cand]` is attained by some valid `X`. Every comparator gate `c_i` is witnessed
at `cand = 2^k + 2^i ≤ hi_cand` vs `cand = 2^k`; every borrow gate `b_i` (`1 ≤ i ≤ max_b`) is witnessed at
`cand = 2^k + 2^i` (where `b_i = 1`, flipping `r_i`) vs `cand = 2^k + 1` (`b_i = 0`); and `b_k` (emitted only at `j = 0`
with `hi_cand ≥ 2^{k+1}`) is directly witnessed at output `r_k` by `cand = 2^{k+1}` vs `cand = 2^{k+1} + 1`. All 8
branches of `build_divmod_2kp1` are exhaustively verified functional and zero-ODC (`0` dead/const/own-input gates) in
`costs.verify_divmod_small()` across `k ∈ {1, 2, 3, 4}` (`D ∈ {3, 5, 9, 17}`).

#### §4.2b Stage 1: Uniform structural colex unranking `build_unrank_state(B, 3)` (`U(B, 3)` gates)

`build_unrank_state(c, s_wires, B, 3)` runs the uniform structural colex unranking circuit for `k = 3` elements out
of `B ≥ 8` (with Rule 5b completely removed), maintaining physical state flags `τ_t` (`t ∈ T ⊆ {1, 2, 3}`; initially
`τ_3 = 1`, `τ_0` emits no gate) and a residual bus `s` (initially `s_0`, width `⌈log₂ C(B, 3)⌉`), using signed literals
`(wire, polarity)` so all internal negations are absorbed into 2-input gate tables. At compile time, for every reachable
true remaining count `t* ∈ {0, 1, 2, 3}` it tracks:
- `I_{t*}` (`bus_iv[t*]`): a sorted union of closed integer intervals (merged by `merge_iv_c`, soundly collapsing to
  its enclosing hull `[(a_min, b_max)]` if `len(res) > IV_CAP = 8`; block-splitting `split_blocks_c` over `width`-bit
  blocks soundly collapses to the enclosing block hull whenever `ke − k > BLOCK_CAP = 4`),
- `P_{t*}` (`pending_shifts[t*]`): the set of bit indices `j` where a Rule-4b shift `+2^j` may currently be active,
- `r4b_msb_only[t*]`: when set to `(w_{t*} − 1, C(p, t*))`, records that `t*` was entered exclusively via a Rule-4b
  transition on MSB `j = w_{t*} − 1` from an unshifted predecessor with `s_min − C(p + 1, t* + 1) = C(p, t*)`.

At each step `p = B − 1` down to `0`, the builder records `T_pre[p] = (τ_2, τ_3)` (signed literals, defaulting to
`ZERO_L` before `τ_2` exists) and executes the five uniform rules:
1. **Bus trim:** truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if max is `1`) and reduce every
   `I_{t*}` modulo `2^{b_p}` via `mod_iv_c`.
2. **Per-state comparison & Rule 3 (cap-prefix carry folding):** for each `t ∈ T` (`t ≥ 1`), if `C(p, t) = 0`, set
   `ι_t = τ_t`; if `C(p, t) ≥ C(p + 1, t)`, skip `t` (`p` is never taken). Otherwise put
   `w_t = min(b_p, ⌈log₂ C(p + 1, t)⌉)`, `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`), `c = C(p, t)`, and
   `neg = 2^{w_t + 1} − c` (bits `k_j`), and form the ripple carry chain of `s[:w_t] + neg`:
   - *`only_msb_ge` shortcut:* if `r4b_msb_only[t] = (w_t − 1, c)`, omit all carry gates at `j ≥ r_t` and set top
     carry `c_{w_t} = s_{w_t − 1}`.
   - *Rule 3 (cap-prefix carry omission):* otherwise, whenever `P_t = ∅`, `j ≥ r_t`, `k_j = 1`, bit `j` of `c` is `0`,
     and `(c & ¬(2^{j+1} − 1)) | 2^j ≥ C(p + 1, t)`, omit the OR gate (`c_{j+1} = c_j`) and mark bit `j` in `M_skip`.
3. **Rule 5 (sound guard omission):** omit the state guard `τ_t` (`ι_t = c_{w_t}`)
   iff for every other reachable true state `t' ∈ dom(I) \ {t}` (including `t' = 0` when present), either:
   - *(a) interval exclusion:* under `only_msb_ge`, `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}`; otherwise
     `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < c` (computed exactly by `_max_masked_on_interval`), OR
   - *(b) `t = 1` dominance:* `t = 1`, `t' ≥ 1`, and either `C(p, t') = 0` or (`C(p, t') ≤ c` and `w_{t'} ≥ w_1`).
   Set `active_lits[p] = ∨_{t ∈ T} ι_t` and update `τ'_t = (τ_t ∧ ¬ι_t) ∨ ι_{t+1}` for each active `t ≥ 1` (no Rule-5b
   state-flag relaxation is present anywhere in `build_unrank_state`).
4. **Rules 1, 2, and 4b (carry-delta residual update):** skip `t = 1` (Rule 1: transitions to `t* = 0`, which never
   reads `s`). For `t ≥ 2`, trim `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉` and update only bits
   `j < min(b_{p−1}, w_t, r_t)` (Rule 2): normally `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))`. Under Rule 4b (eligible iff
   every `j_1 ∈ P_t` satisfies `(j_1 ≥ r_t ∧ j < j_1)` or `(j_1 = j ∧ k_j = 1)`), if `c_j ≠ 0` and
   `_check_multistep_r4b(p, t, j, c, C(p + 1, t))` holds — i.e., `low = c mod 2^j > 0`,
   `s_min = (c & ¬(2^j − 1)) + 2^j` satisfies `s_min + 2^j ≥ C(p + 1, t)`,
   `hi = min(C(p + 1, t) − 1, s_min + low − 1) − c < 2^j`, and the forced-take chain `(p − u, t − u)` satisfies
   `C(p − u, t − u) ≤ lo_u ≤ hi_u < 2^j` until `t − u = 1` or `⌈log₂ C(p − u, t − u − 1)⌉ ≤ j` — replace `c_j` by
   `1` in the residual update (`s_j ← s_j ⊕ ι_t` if `k_j = 0`, no-op if `k_j = 1`) and record `j` in `P'_{t−1}` (and
   `(j, s_min − c)` in `r4b_msb_only[t − 1]` when `j = r_t − 1`, `P_t = ∅`, and `t − 1` has no stay transition).
5. **Signed-literal return (`0` NOTs):** `build_unrank_state` returns `(active_lits, T_pre)` directly as signed
   literals without emitting any trailing NOT gates, because every consumer in Stages 2–3 absorbs polarity into its
   2-input gate tables.

**Whole-range proof of simulation invariants (I1)–(I3) for all `B ≥ 8` (`k = 3`).**
For any valid rank `s_0 ∈ [0, C(B, 3))`, let `T_{s_0} = {b_1 < b_2 < b_3}` be the `s_0`-th 3-subset in colex order,
and at the start of step `p` let `t* = |T_{s_0} ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(b_u, u) ∈ [0, C(p + 1, t*))` be
the exact combinatorial residual. By downward induction on `p = B − 1, …, 0`:
- **(I1)** `τ_t = [t* = t]` identically for every `t ∈ T`.
- **(I2)** If `t* ≥ 1`, letting `s_lo = s_bus mod 2^{w_{t*}}`, either `s_lo = r*` (unshifted), or `s_lo = r* + 2^j`
  for some `j ∈ P_{t*}` with `j < w_{t*}` such that `C(p, t*) ≤ r* < 2^j` and the forced-take chain invariant holds
  along `(p − u, t* − u)` until `t* − u = 1` or bit `j` is dropped; moreover, whenever
  `r4b_msb_only[t*] = (w_{t*} − 1, C(p, t*))`, bit `s_{w_{t*} − 1} = [r* ≥ C(p, t*)]`.
- **(I3)** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}`.

*Proof.* Base `p = B − 1` is immediate (`t* = 3`, `τ_3 = 1`, `s_bus = r* = s_0 ∈ [0, C(B, 3)) = I_3`, `P_3 = ∅`).
Assume (I1)–(I3) hold at step `p`; we verify each rule preserves correctness and (I1)–(I3) to `p − 1`:
- **Bus trim:** For `t* ≥ 1`, `r* < C(p + 1, t*) ≤ 2^{b_p}`; reducing `s` mod `2^{b_p}` preserves `r*` and drops any
  shift `2^j` with `j ≥ b_p`. `mod_iv_c` computes an exact superset of `{x mod 2^{b_p} : x ∈ I_{t*}}`, preserving (I3).
- **Exactness of `c_{w_{t*}} = [r* ≥ C(p, t*)]`:** Let `c = C(p, t*)`, `cap = C(p + 1, t*)`, `w = w_{t*}`.
  - *No skips, `s_lo = r*`:* `r* + (2^{w+1} − c) ≥ 2^{w+1} ⇔ r* ≥ c`, so the ripple carry-out `c_w = [r* ≥ c]`.
  - *Pending shift `s_lo = r* + 2^j` (`j ∈ P_{t*}`):* Since `P_{t*} ≠ ∅`, Rule 3 is disabled. By (I2), `c ≤ r* < 2^j`,
    so `r* + 2^j ≥ c` and `r* + 2^j < 2^{j+1} ≤ 2^w`, hence the carry-out is `1 = [r* ≥ c]` and all low carries
    `c_0, …, c_j` depend only on `(r* + 2^j) mod 2^j = r* mod 2^j`, matching the unshifted carries.
  - *`only_msb_ge` (`r4b_msb_only[t*] = (w − 1, c)`):* By (I2), `s_{w−1} = [r* ≥ c]` directly, and low carries
    `j < r_{t*}` are computed normally without omission.
  - *Rule 3 (cap-prefix carry omission at `j ≥ r_{t*}`, `P_{t*} = ∅`, `k_j = 1`, `c_j = 0`,
    `hi_j = (c & ¬(2^{j+1} − 1)) | 2^j ≥ cap`):* Here `s_lo = r* < cap`, and `c_j = 0, k_j = 1` implies `j > v_2(c)` so
    `k_u = 1 − c_u` for all `u ≥ j`. Comparing `r*_hi = r* >> (j + 1)` and `c_hi = c >> (j + 1)`:
    (i) if `r*_hi > c_hi`, at the highest differing bit `h > j` we have `r*_h = 1, c_h = 0, k_h = 1`, forcing carry `1`
    out of bit `h` and propagating `1` to `c_w = 1 = [r* ≥ c]` independently of `c_{j+1}`;
    (ii) if `r*_hi = c_hi`, then `r*_j` must be `0` (else `r* ≥ hi_j ≥ cap`, contradicting `r* < cap`), so
    `c_j ∨ r*_j = c_j` identically;
    (iii) if `r*_hi < c_hi`, at the highest differing bit `h > j` we have `r*_h = 0, c_h = 1, k_h = 0`, forcing carry `0`
    out of bit `h` and propagating `0` to `c_w = 0 = [r* ≥ c]` independently of `c_{j+1}`. Since `j ≥ r_{t*}`, Rule 2
    never reads `c_u` for `u ≥ r_{t*}`.
- **Soundness of Rule 5 (guard omission):** Fix `t ≠ t*` with `can_omit = True`. By (I3), `s_bus ∈ I_{t*}`, so
  `x = s_bus mod 2^{w_t} ∈ I_{t*} mod 2^{w_t}`:
  - Under clause (a) without `only_msb_ge`: omitting an OR gate `c_{j+1} = c_j` acts identically to forcing `s_j = 0` at
    every `j ∈ M_skip`, so the carry chain computes `[x & ¬M_skip ≥ C(p, t)]`. Because `_max_masked_on_interval` computes
    the exact maximum of `u & ¬M_skip` over every interval `[a, b]`, `max < C(p, t)` implies `c_{w_t} = 0` on every
    execution in state `t*`. Under `only_msb_ge`, `max(x) < 2^{w_t − 1}` implies `s_{w_t − 1} = 0`. Thus `ι_t = 0`.
  - Under clause (b) (`t = 1`, `t* ≥ 1`): if `C(p, t*) = 0`, then `ι_{t*} = τ_{t*} = 1` unconditionally; otherwise
    `C(p, t*) ≤ C(p, 1)` and `w_{t*} ≥ w_1`. If `t*` has a pending shift, (I2) already gives `r* ≥ C(p, t*)`; if `t*`
    is unshifted, `c_{w_1} = 1` implies `r* ≥ x ≥ x & ¬M_skip ≥ C(p, 1) ≥ C(p, t*)`. In both cases `c_{w_1} = 1 ⇒ ι_{t*} = 1`,
    so `ι_1` never turns `active_lits[p]` from `0` to `1` falsely; `t = 1` never modifies `s` (Rule 1); and
    `stay_1 = τ_1 ∧ ¬ι_1 = 0` identically (preserving exact `(I1)` with zero exceptions).
  Hence `active_lits[p] = [p ∈ T_{s_0}]`, `ι_t = [t* = t ∧ p ∈ T_{s_0}]` for all `t ≥ 2`, and `τ'_t = [t*' = t]` (preserving (I1)).
- **Exactness of Rules 1, 2, 4b, `only_msb_ge`, at-most-one-active-shift, and interval updates (preserving (I2)–(I3)):**
  First, at any step `(p, t)` with `rem_cap = C(p, t − 1) = cap − c > 1` (`rem_w = ⌈log₂ rem_cap⌉`, so
  `2^{rem_w − 1} < rem_cap`), **at most one bit `j` can ever satisfy `_check_multistep_r4b(p, t, j, c, cap)` — namely
  `j = rem_w − 1`**: `_check_multistep_r4b` requires `low = c mod 2^j > 0` and `s_min + 2^j ≥ cap`, where
  `s_min = c − low + 2^j < c + 2^j`, yielding `c + 2^{j+1} > s_min + 2^j ≥ cap = c + rem_cap > c + 2^{rem_w − 1}`,
  so `j ≥ rem_w − 1`, while the loop only tests `j < min(w_t, rem_w) ≤ rem_w`.

  Now assume `t* ≥ 2` and `p ∈ T_{s_0}` (`ι_{t*} = 1`, `r* ≥ c = C(p, t*)`), so `y = r* − c < C(p, t* − 1) ≤ 2^{r_{t*}}`
  (only bits `j < min(b_{p−1}, w_{t*}, r_{t*})` are read at steps `≤ p − 1`, justifying Rules 1–2). By (I2), at most
  one shift is active on the current execution: either `s_lo = r*` or `s_lo = r* + 2^{j_1}` (`j_1 ∈ P_{t*}`,
  `j_1 < w_{t*}`, `0 < c ≤ r* < 2^{j_1}`):
  - **Case 1 (unshifted `s_lo = r*`, or dropped old shift `s_lo = r* + 2^{j_1}` with `j_1 ≥ r_{t*}`):**
    For every updated bit `j < min(b_{p−1}, w_{t*}, r_{t*})`, `j < r_{t*} ≤ j_1` so `s_lo mod 2^{r_{t*}} = r* mod 2^{r_{t*}}`,
    whence `s_j = r*_j` and `c_j(s_lo) = c_j(r*)` match unshifted subtraction `y = r* − c` identically, and any old
    shift `j_1 ≥ r_{t*}` vanishes modulo `2^{r_{t*}}` at `p − 1` (`w_{t* − 1} ≤ r_{t*} ≤ j_1`).
    - At every non-folded bit `j`: `ns[j] = r*_j ⊕ c_j(r*) ⊕ k_j = y_j`.
    - At the unique possible Rule-4b folded bit `j = r_{t*} − 1` (eligible under `j_1 ≥ r_{t*}` since `j < j_1`):
      if `c_j(r*) = 1`, `ns[j] = y_j` (no shift); if `c_j(r*) = 0`, then `r* ∈ [s_min, min(cap − 1, s_min + low − 1)]`,
      so `y = r* − c ∈ [lo, hi]` with `hi < 2^j` (`y_j = 0`), replacing `c_j = 0` by `1` yields `s'_lo = y + 2^j`
      (a single active shift `j ∈ P'_{t* − 1}`), and `_check_multistep_r4b` verifies the forced-take chain
      `C(p − u, t* − u) ≤ lo_u ≤ y_u ≤ hi_u < 2^j` until `t* − u = 1` or bit `j` is dropped.
    - When `r4b_msb_only[t* − 1]` is set (`j = r_{t*} − 1`, `P_{t*} = ∅`, no stay transition into `t* − 1`, and
      `c' = s_min − c = 2^j − low = C(p − 1, t* − 1)`):
      (i) if `c_j = 0`, `s'_lo = y + 2^j` has `s'_j = 1 = [y ≥ c']`;
      (ii) if `c_j = 1` and `r* >> j = c >> j`, `y = (r* mod 2^j) − low < c'` and `y < 2^j`, so `s'_j = 0 = [y ≥ c']`;
      (iii) if `c_j = 1` and `r* >> j = (c >> j) + 1`, `y = 2^j + (r* mod 2^j) − low ≥ 2^j > c'`, so `s'_j = 1 = [y ≥ c']`.
  - **Case 2 (retained old shift `s_lo = r* + 2^{j_1}` with `j_1 < r_{t*}`):**
    Since `0 < c ≤ r* < 2^{j_1}`, we have `y < 2^{j_1}` (`y_u = 0` for `u ≥ j_1`), `r*_u = c_u = 0` and `k_u = 1` for
    all `u ≥ j_1`, and no borrow out of bit `j_1 − 1` (`c_{j_1}(s_lo) = 1`, propagating `c_u(s_lo) = 1` to all `u ≥ j_1`).
    - Bits `j < j_1` are never folded (`r_{t*} − 1 ≥ j_1 > j`), giving `ns[j] = y_j = (y + 2^{j_1})_j`.
    - Bit `j = j_1` has `s_{j_1} = k_{j_1} = c_{j_1}(s_lo) = 1, y_{j_1} = 0`, so both normal update (`flip = 0`) and
      Rule-4b fold (`k_{j_1} = 1`, no-op) leave `ns[j_1] = 1 = (y + 2^{j_1})_{j_1}`.
    - Bits `j > j_1` have Rule 4b blocked (`rule4b_pend_skip`), and normal update with `s_j = 0, k_j = c_j(s_lo) = 1`
      leaves `ns[j] = 0 = (y + 2^{j_1})_j`.
    Hence `s'_bus mod 2^{r_{t*}} = y + 2^{j_1}` (exact same single active shift `j_1 ∈ P'_{t* − 1}`).
  - **Sound interval propagation (`new_bus_iv`, preserving (I3)):**
    For a stay transition (`r* < c`, only occurring on unshifted executions `s_lo = r*` since any active shift satisfies
    `r* ≥ c`), the bus is unchanged and `split_blocks_c` retains `[lo, min(hi, c − 1)]`. For a take transition from
    `t + 1` to `t`, `hi_cap = 2^{w_{ab}} − 1` whenever `P_{t+1} ≠ ∅`, so `s_lo ∈ [c_{ab}, hi_cap]` always lies in
    `[slo, shi]`. Bits `≥ r_{ab}` are untouched; on bits `< r_{ab}` (`sr = 2^{r_{ab}}`), if `(rhi − rlo) ≥ sr` or
    `ylo > yhi`, `_shift_blk` returns the full block `[(off_r, off_r + sr − 1)]`; otherwise:
    - if unshifted (`s_lo = r*`) or dropped (`j_1 ≥ r_{ab}`, `2^{j_1} ≡ 0 mod sr`), `(s_lo − c_{ab}) mod sr = y`, so `y`
      lies in `[ylo, yhi]` and any new fold `y + 2^{sj}` (`sj ∈ shifts_in`) lies in `[min(sr−1, ylo+2^{sj}), min(sr−1, yhi+2^{sj})]`;
    - if retained (`j_1 < r_{ab}`), by Case 2 `s'_lo = (r* − c_{ab}) + 2^{j_1} = (s_lo − c_{ab}) mod sr` (as
      `0 ≤ r* − c_{ab} < 2^{j_1}` and `2^{j_1+1} ≤ sr`), which already lies in `[ylo, yhi]`.
    Since `split_blocks_c` and `merge_iv_c` only widen via sound hulls, `s'_bus ∈ new_bus_iv[t*']`, completing (I2)–(I3). ∎

#### §4.2c Stages 2–4: Routing, recursive general decoder `GDec_gen(m)`, and coin masking

Let `w_m = ⌈log₂ m⌉`.
- **Stage 2 (Per-block coordinate routing, `(4·B − 9)·w_m` gates):**
  Compute `d12 = x_1 ⊕ x_2`, `d13 = x_1 ⊕ x_3`, `d23 = x_2 ⊕ x_3` (`3·w_m` gates), then `coord[0] = x_1` (`0`),
  `coord[1] = x_1 ⊕ (τ_2^{(1)} ∧ d12)` (`2·w_m`), `coord[p] = (x_1 ⊕ (τ_2^{(p)} ∧ d12)) ⊕ (τ_3^{(p)} ∧ d13)` for
  `2 ≤ p ≤ B − 3` (`4·w_m` each), `coord[B − 2] = x_2 ⊕ (τ_3^{(B−2)} ∧ d23)` (`2·w_m`), and `coord[B − 1] = x_3` (`0`).
  Whenever `active_lits[p] = 1`, `coord[p]` equals `x_1`, `x_2`, or `x_3` (guaranteed in `[0, m)`).
- **Stage 3 (Recursive general gated one-hot decoder `build_gated_onehot_gen(m)`, `B · GDec_gen(m)` gates):**
  - If `m = 1`: return `[en]` (`0` gates).
  - If `m = 2^t`: invoke `build_gated_onehot_pow2_lits(c, bits[:t], en)` (`GDec(t)` gates): for `t = 1`,
    `[en ∧ ¬b_0, en ∧ b_0]` (`2` gates); for `t ≥ 2`, split `t = t_lo + t_hi` (`t_lo = ⌊t/2⌋, t_hi = ⌈t/2⌉`), compute
    gated `GDec(t_lo)` on low bits (`2^{t_lo}` wires) and ungated `Dec_pow2(t_hi)` on high bits (`2^{t_hi}` wires), and
    form their `2^t` pairwise ANDs (`GDec(t) = GDec(t_lo) + Dec_pow2(t_hi) + 2^t`).
  - If `2^{k−1} < m < 2^k`: compute `en_lo = en ∧ ¬b_{k−1}` and `en_hi = en ∧ b_{k−1}` (`2` gates), then recurse with
    `build_gated_onehot_pow2_lits(bits[:k−1], en_lo)` for `[0, 2^{k−1})` and
    `build_gated_onehot_gen(bits[:⌈log₂(m − 2^{k−1})⌉], en_hi, m − 2^{k−1})` for `[2^{k−1}, m)`.
  - Total gate count: `GDec_gen(m) = GDec_gen_exact(m)` (for `m = 2^t`, `GDec_gen(2^t) = GDec(t)`; for `m = 2^k + 1`,
    `GDec_gen(2^k + 1) = 2 + GDec(k)`, e.g., `GDec_gen(17) = 2 + 26 = 28`, `GDec_gen(9) = 2 + 14 = 16`; for
    `m = 2^{s_m}·(2^{k_m} + 1)` with `s_m ≥ 1`, `Circuit` memoization deduplicates any shared ungated `Dec_pow2`
    sub-gates on overlapping low-order bits, e.g., `GDec_gen(72) = 102`).
- **Stage 4 (Coin masking, `B · m` gates):** `q_2[q] = u[q] ⊕ oh[q]` for all `q ∈ [B·m]`.

**Honest-execution irredundancy and §8.5 exhaustive verification for Stages 2–4 (`rules.md` §5 kind 3):**
- Every `d12[j], d13[j], d23[j]` depends on independent coordinates `(x_1, x_2, x_3) ∈ [m]^3` whose bit `j` takes both
  `0` and `1` independently, and is observed directly when `p` is active in slot `2` or `3`.
- In `build_gated_onehot_gen(m)`, every internal wire is either an ungated decoder indicator on `bits` or an `en`-gated
  indicator of a unique strict subset of `[0, m)` (when `en = 0` all outputs are `0`; when `en = 1` each value
  `v ∈ [0, m)` uniquely activates output `v`), so no two wires share the same Boolean function on `{0, 1} × [0, m)`
  (verified exhaustively for global non-descendant wire replacement across `m ∈ {2,3,4,5,6,8,9,12,16,17,32,33,72}` in
  `costs.verify_gdec_gen_kind3()`).
- Each coin-masking XOR `q_2[q] = u[q] ⊕ oh[q]` depends on its own independent coin `u[q]` appearing nowhere else.
- Exhaustive §8.5 composite `Query_flex` functional reference verification (`oh == want_oh`, `q_2 == u ⊕ want_oh`,
  `cw == want_cw` on 100% of all `21,000` indices of `(B = 8, m = 5, b = 3)` and all `36,288` indices of
  `(B = 8, m = 6, b = 3)`) AND exhaustive restricted ODC check (`0` removable gates on all `21,000` indices of
  `(B = 8, m = 5, b = 3)`) pass in `costs.verify_e2e_flex_small()`.

### 4.3 Answer: `G_A,j = B · m · b · (C(B − 1, 2) · K^2 − 1)`

Addressing costs `0` gates (§1.2). For each of the `B · m · b` output bits `D_j[p, x_p, j]`, `build_answer_flex` XORs the
`N_t = C(B − 1, 2) · K^2` fetched bits (`N_t − 1` XOR gates per output, `0` NOT gates), totaling
`G_A,j = B · m · b · (C(B − 1, 2) · K^2 − 1)`.

**Global §5 kind-3 irredundancy:** Fix any `q_j` containing at least one `1` in every vertex's chunks (which holds with
positive probability on honest queries). Every fetched bit `T[pi, ca, cb][v_a, v_b][p, x_p, j]` is an independent linear
combination over the disjoint database variables of its `(triple, chunk_a, chunk_b, x_p, j)` slice. Hence every prefix
XOR accumulator inside `build_answer_flex` computes a strictly distinct non-empty linear function of the database `x`
with pairwise disjoint variable supports across distinct outputs `(p, x_p, j)`.

### 4.4 Reconstruct: `G_R = 3 · B · m · b + 2 · b − 3`

`build_reconstruct_flex(c, oh_w, a1_w, a2_w, cw_w, b)` executes two stages:
1. **Word-bit accumulators (`b · (3·B·m − 1) = 3·B·m·b − b` gates):** For each `j ∈ [b]`, compute
   `d[q, j] = a_1[q, j] ⊕ a_2[q, j]`, `p[q, j] = oh[q] ∧ d[q, j]`, and prefix XORs
   `acc[q, j] = acc[q − 1, j] ⊕ p[q, j]` (`acc[0, j] = p[0, j]`), outputting `word[j] = acc[B·m − 1, j]`.
2. **Exact general binary MUX tree `build_mux_tree_gen(word, cw)` (`3·(b − 1)` gates):**
   Recursively split `N = len(wires) ≥ 2` at `half = 2^{k−1}` (`2^{k−1} < N ≤ 2^k`): select `lo` on `wires[:half]` using
   `cw[:k−1]`, select `hi` on `wires[half:]` using `cw[:⌈log₂(N − half)⌉]`, and combine via one 3-gate 2-to-1 MUX
   `lo ⊕ (cw[k − 1] ∧ (lo ⊕ hi))`. By induction on `N`, the number of 2-to-1 MUXes is
   `(half − 1) + (N − half − 1) + 1 = N − 1`, giving `3·(b − 1)` gates (`0` NOT gates).

Total client reconstruction gates:

    G_R = (3 · B · m · b − b) + (3 · b − 3) = 3 · B · m · b + 2 · b − 3.

**Global honest-execution non-descendant wire-replacement proof (`rules.md` §5 kind 3) for all `B ≥ 8, m ≥ 4, b ≥ 1`:**
- Because each database word bit `j ∈ [b]` has completely independent database variables `x[…, j]` and `cw ∈ [b]` is
  independent of `(s, x_1, x_2, x_3, u)`, setting `cw = j` exposes `word[j]` directly at `out` while fixing all other
  slices `j' ≠ j` to `0` (`x[…, j'] = 0`).
- Inside slice `j`, for any `q = (p, x_p) ∈ [B·m]`, setting `x = 0` forces `a_1 = a_2 = d = p = acc = 0` while `oh[r]`
  and `cw[k]` vary freely, eliminating `0, 1`, all `oh[r], ¬oh[r]`, all `cw[k], ¬cw[k]`, and all negated slice wires.
- Choosing a single nonzero triple `(b_1, b_2, b_3)` containing `q` with `u = 0` (making `a_1 = 0, a_2[q, j] = 1`) vs
  `u = oh` (making `a_1[q, j] = 1, a_2 = 0`) independently toggles `a_1[q, j]` and `a_2[q, j]` while `d[q, j] = 1`,
  separating `d[q, j]` from `a_1[q, j]` and `a_2[q, j]`, and distinguishing every `q ≠ q'` by choosing a triple
  containing `q` and not `q'` (possible for all `B ≥ 8`).
- Separating `p[q, j]` from `d[q, j]` uses a triple containing `(p, x_p')` (`x_p' ≠ x_p`, so `oh[q] = 0`) with nonzero
  database bit at `(p, x_p)` and `u` activating the other two vertices (`d[q, j] = 1, p[q, j] = 0`).
- Separating `acc[q, j]` from `acc[q', j]` (`q' < q`) uses a triple whose smallest coordinate is `q` (`acc[q', j] = 0,
  acc[q, j] = 1`), and separating `acc[q, j]` from `p[q, j]` uses a triple with `q` as its second coordinate and
  `u` flipping the first coordinate (`acc[q − 1, j] = 1, p[q, j] = 1, acc[q, j] = 0`).
- Finally, inside `build_mux_tree_gen(word, cw)`: at every recursive split `(lo, hi)` controlled by `sel = cw[k − 1]`,
  `lo` depends exclusively on word slices `j ∈ L` (`L ⊆ [0, half)`) and `hi` exclusively on `j ∈ R` (`R ⊆ [half, b)`),
  with `L ∩ R = ∅` and both `L, R` non-empty (since `half < N`). Independent databases set `lo` and `hi` to all four
  pairs in `{0, 1}^2` for every valid `cw ∈ [b]`, while `cw ∈ L` (`sel = 0`) and `cw ∈ R` (`sel = 1`) both occur on
  valid indices. Hence all three gates `δ = lo ⊕ hi`, `π = sel ∧ δ`, and `m_out = lo ⊕ π` of every MUX are strictly
  irredundant against every constant and every non-descendant wire in `Reconstruct`.
- Mechanically verified exhaustively across all `363` gates of `Reconstruct(B = 8, m = 5, b = 3)` in
  `costs.verify_e2e_flex_small()`.

---

## 5. Exact arithmetic at `n = 10^{10}` (`k102_m17_b12_K2`, `pad`)

Parameters: `B = 102`, `m = 17` (`d_m = 2^4 + 1`), `b = 12` (`4 · (2^1 + 1)`), `K = 2` (balanced chunk widths `[9, 8]`,
`r_hi = 1, g_hi = 9, g_lo = 8`).
- `H = C(102, 3) = 102 · 101 · 100 / 6 = 171,700`.
- `P_pairs = C(102, 2) = 102 · 101 / 2 = 5,151`.
- `n_0 = 171,700 · 17^3 · 12 = 171,700 · 4,913 · 12 = 10,122,745,200 ≥ 10^{10}` (`pad`, `rules.md` §5.3).
- `eb = (102 − 2) · 17 · 12 = 20,400`, satisfying `16,384 = w/2 < 20,400 ≤ 32,768 = w` (`r_blk = 1`, `2·eb = 40,800 > w`).
- `Q_G = 2^9 + 2^8 = 512 + 256 = 768`.
- `N_rec = P_pairs · Q_G^2 = 5,151 · 589,824 = 3,038,183,424` records.
- `S_j = (3,038,183,424 − 1) · 32,768 + 20,400 = 99,555,194,425,264` bits (`≤ 10^{14}`).
- `R_j = B_j = 5,151 · 2^2 = 20,604` blocks; `U_j = 20,604 · 20,400 = 420,321,600` bits.
- `G_A,j = 102 · 17 · 12 · (C(101, 2) · 4 − 1) = 20,808 · (5,050 · 4 − 1) = 20,808 · 20,199 = 420,300,792` gates.
- `W = 32,768 · 20,604 + 420,300,792 = 675,151,872 + 420,300,792 = 1,095,452,664`.
- `G_P,j = 3 · 171,700 · 17 · 12 · (768 − 2 − 17) · (768 − 2) = 105,080,400 · 749 · 766 = 60,288,198,213,600` gates.
- `P = S_j + G_P,j = 99,555,194,425,264 + 60,288,198,213,600 = 159,843,392,638,864`.
- `C_q,j = 102 · 17 = 1,734`, `C_a,j = 102 · 17 · 12 = 20,808`, `C = 1,734 + 20,808 = 22,542` bits.
- `G_Q = 1,005` (`DivMod`: `150 + 339 + 284 + 232`) `+ 5,204` (`U(102, 3)`) `+ 1,995` (`(4·102 − 9)·5`)
  `+ 2,856` (`102 · GDec_gen(17) = 102 · 28`) `+ 1,734` (`B · m`) `= 12,794` gates (`0` NOTs).
- `G_R = 3 · 102 · 17 · 12 + 2 · 12 − 3 = 62,424 + 21 = 62,445` gates (`0` NOTs).
- `L = 12,794 + 62,445 = 75,239` gates.
- Products: `W · C = 1,095,452,664 · 22,542 = 24,693,693,951,888` (`2.4694 × 10^{13}`);
  `W · L = 1,095,452,664 · 75,239 = 82,420,762,986,696` (`8.2421 × 10^{13}`).

*Small-case hand check (`B = 8, m = 5, b = 3, K = 2`, widths `[3, 2]`, `Q_G = 12`, `H = 56, P_pairs = 28, n_0 = 21,000`):*
`G_P,triple = 3 · 5 · (12 − 2 − 5) · (12 − 2) = 750`, `G_A = 8 · 5 · 3 · (21 · 4 − 1) = 9,960`,
`G_R = 3 · 8 · 5 · 3 + 2 · 3 − 3 = 363`, `G_Q = 522`, all matching `costs.small_case_test()` with `0` NOTs and `0`
removable ODC gates.

---

## 6. Sources and implementation notes

- Builds on the 2D-tiled complete `K_B^(3)` Woodruff–Yekhanin two-server PIR scheme (`wy-kb3-tile`), generalizing
  inner block and word dimensions from powers of two to Fermat-factor integers `2^s · (2^k + 1)` via zero-ODC restoring
  division (`build_divmod_2kp1`), balanced unequal chunking `(g_hi, g_lo)` with descending-size power-of-two sub-table
  alignment (`0` addressing gates), recursive general gated decoders (`build_gated_onehot_gen`), and exact `(b − 1)`-MUX
  trees (`build_mux_tree_gen`).
- `costs.py` uses Python's standard library only (`0.10 s`, `21 MB` RSS in `size` mode; `1.82 s`, `62 MB` RSS in
  `small_case_test` mode with `branches_covered = true` across all 23 unranking and division branches).
