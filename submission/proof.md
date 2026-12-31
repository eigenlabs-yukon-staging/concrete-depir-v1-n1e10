# 2D-Tiled Complete `K_B^(3)` Woodruff–Yekhanin Two-Server PIR (`wy-kb3-tile`)

## 0. Theorem and exact cost formulas

**Theorem.** For every quadruple of integers `B ≥ 6`, `t ≥ 2` (`m = 2^t`), `s ≥ 0` (`b = 2^s`), and uniform chunk
width `g ≥ 2` dividing `m` (putting `K = m / g`, `Q_G = K · 2^g`, `H = C(B, 3)`, `P_pairs = C(B, 2)`,
`n_0 = H · m^3 · b`, `eb = (B − 2) · m · b`, `r_blk = ⌈eb / w⌉`, and 4 KiB block size `w = 32,768`), there is a
two-server information-theoretic PIR scheme (`wy-kb3-tile`) for databases of `n_0` bits with:
- **Perfect correctness** (`ε_c = 0`, `kc = p`) and **perfect one-server privacy** (`ε_p = 0`, `kp = p`),
- **Identical per-server quantities** (`j ∈ {1, 2}`):
  - `S_j = P_pairs · Q_G^2 · r_blk · w`,
  - `R_j = B_j = P_pairs · K^2 · r_blk`,
  - `U_j = P_pairs · K^2 · eb` (`≤ w · B_j`),
  - `G_A,j = B · m · b · (C(B − 1, 2) · K^2 − 1)`,
  - `G_P,j = 3 · H · m · b · (Q_G − K − m) · (Q_G − K)`,
  - `C_q,j = B · m`, `C_a,j = B · m · b`,
- **Client gate counts:**
  - `G_Q = U(B, 3) + (4·B − 9)·t + B · GDec(t) + B · m`, where `U(B, 3)` is the exact procedure-defined gate count of
    `build_unrank_state(B, 3)` in `costs.py` (`U(26, 3) = 777`, `U(32, 3) = 1,081`, `U(63, 3) = 2,763`),
    `Dec_pow2(1) = 0`, `Dec_pow2(k) = Dec_pow2(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k` (`k ≥ 2`), and
    `GDec(1) = 2`, `GDec(k) = GDec(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k` (`k ≥ 2`),
  - `G_R = 3·B·m·b + 2·b − 3`.

**Headline point at `n = 10^{10}` bits (`k32_t6s3_g8`: `B = 32, t = 6, s = 3, g = 8`, `m = 64, b = 8, K = 8`, `pad`):**
`n_0 = 10,401,873,920 ≥ 10^{10}`, yielding:
- **`W = 1,527,758,848`** (`R = B_blk = 31,744`, `G_A = 487,571,456`),
- **`S = 68,169,720,922,112`** (`68.17T ≤ 10^{14}`),
- **`C = 18,432`** (`C_q = 2,048`, `C_a = 16,384`),
- **`L = 55,888`** (`G_Q = 6,723`, `G_R = 49,165`),
- **`P = 98,880,441,024,512`** (`98.88T`),
- **`W · C = 2.8160 × 10^{13}`**, **`W · L = 8.5383 × 10^{13}`**.

## 1. Construction

### 1.1 Vector-valued `K_B^(3)` polynomial & 2D bilinear pair-table decomposition

Enumerate all `H = C(B, 3)` 3-subsets `T_0, …, T_{H−1}` (`T_r = (b_1 < b_2 < b_3)`) of `[B]` in colexicographic order.
Index a database `x ∈ {0, 1}^{n_0}` (`n_0 = H · m^3 · b`) by `i = c_w + b · (x_1 + m · (x_2 + m · (x_3 + m · r)))`
(`c_w ∈ [b]`, `x_1, x_2, x_3 ∈ [m]`, `r ∈ [H]`) via free binary bit-slicing (since `m = 2^t` and `b = 2^s` are powers
of two). Define the `b`-bit vector-valued homogeneous degree-3 polynomial over `F_2`:

    F(y) = ⊕_{r=0}^{H−1} ⊕_{x_1, x_2, x_3 ∈ [m]} x[r, x_1, x_2, x_3] · y[b_1(r), x_1] · y[b_2(r), x_2] · y[b_3(r), x_3] ∈ {0, 1}^b.

For each block `p ∈ [B]`, offset `x_p ∈ [m]`, and word bit `j ∈ [b]`, the partial derivative `D[p, x_p, j](u) = ∂F_j/∂y[p, x_p](u)`
is the XOR over all `C(B − 1, 2)` unordered pairs `{a, b_p} ⊆ [B] \ {p}` (`a < b_p`) of the bilinear contraction along
axes `a` and `b_p` of the unique triple `T = {a, b_p, p}`:

    D[p, x_p, j](u) = ⊕_{{a, b_p} ⊆ [B] \ {p}}  ⊕_{x_a, x_b ∈ [m]} x[{a, b_p, p}, x_a, x_b, x_p, j] · u[a, x_a] · u[b_p, x_b].

Partition each block's `m` coordinates into `K = m / g` uniform chunks of width `g` (`c_a ∈ [K]`, chunk mask
`u_a[c_a] ∈ {0, 1}^g`). Then each bilinear contraction decomposes as a sum over `K^2` chunk pairs `(c_a, c_b) ∈ [K]^2`:

    ⊕_{x_a, x_b ∈ [m]} x[T, x_a, x_b, x_p, j] · u[a, x_a] · u[b_p, x_b]
        = ⊕_{c_a, c_b ∈ [K]} T_{a, b_p}[c_a, u_a[c_a], c_b, u_b[c_b]][p, x_p, j],

where for each unordered pair `{a, b_p}` (`P_pairs = C(B, 2)` pairs) and each `(c_a, m_a, c_b, m_b) ∈ ([K] × {0, 1}^g)^2`
(`Q_G^2` entries, with `Q_G = K · 2^g`), the table entry `T_{a, b_p}[c_a, m_a, c_b, m_b]` packs all `B − 2` third
blocks `p ∉ {a, b_p}`, all `m` offsets `x_p ∈ [m]`, and all `b` word bits `j ∈ [b]` into one contiguous payload of
`eb = (B − 2) · m · b` bits, stored in `r_blk = ⌈eb / w⌉` dedicated 4 KiB blocks (`w · r_blk` bits, zero-padded to
block boundary if `eb < r_blk · w`; zero server MUX gates). Whenever `m_a = 0` or `m_b = 0`, the stored entry is
identically `0^{eb}` (requiring `0` preprocessing gates).

### 1.2 Protocol

- **Preprocess (`Preprocess_1, Preprocess_2`):** Both servers compute all `C(B, 2)` pair tables via the shared-1D /
  disjoint-2D per-triple circuit `build_preprocess_triple` across all `H = C(B, 3)` disjoint triples and `b` word bits.
- **Query (`Query(i; u)`):** On `i = (c_w, x_1, x_2, x_3, r)` and uniform `u ∈ {0, 1}^{B·m}`, compute the weight-3
  indicator `oh ∈ {0, 1}^{B·m}` via `build_query(B, t)`, send `q_1 = u` to server 1 (free wiring) and
  `q_2 = u ⊕ oh` to server 2 (`C_q,j = B·m`), and keep `(oh, c_w)` as client state.
- **Answer (`Answer_j(q_j)`):** For every pair `{a, b_p}` (`C(B, 2)` pairs) and every chunk pair `(c_a, c_b) ∈ [K]^2`,
  server `j` directly addresses the `r_blk` blocks of `T_{a, b_p}[c_a, u_a[c_a], c_b, u_b[c_b]]` by fixed constant
  table base + raw query chunk bits `u_a[c_a] ∥ u_b[c_b]` (`0` address gates! Note `Q_G = K · 2^g` is a power of 2
  whenever `K` is a power of 2, and in general each `(pair, c_a, c_b)` sub-block of `2^{2g} · r_blk` blocks has a
  compile-time constant aligned base address, so `0` address gates for every `g | m`!), reading
  `R_j = B_j = P_pairs · K^2 · r_blk` distinct blocks (`U_j = P_pairs · K^2 · eb` used bits), and XORs the
  `C(B − 1, 2) · K^2` terms per output bit `(p, x_p, j)` to emit `a_j = D(q_j) ∈ {0, 1}^{B·m·b}` (`C_a,j = B·m·b`).
- **Reconstruct (`Reconstruct(oh, a_1, a_2, c_w)`):** For each `j ∈ [b]`, compute
  `word[j] = ⊕_{q=0}^{B·m − 1} (oh[q] ∧ (a_1[q, j] ⊕ a_2[q, j]))`, then select `word[c_w]` via the `3·(b − 1)`-gate
  MUX tree `M(b, 1)`.

## 2. Correctness (`ε_c = 0`) and Privacy (`ε_p = 0`)

- **Correctness:** For every `j ∈ [b]`, the bilinear chunk decomposition evaluates `D[p, x_p, j](q_j)` identically
  (all `P_pairs · K^2 · r_blk` reads hit distinct blocks in distinct sub-tables `(pair, c_a, c_b)`). Since `q_2 = q_1 ⊕ oh`
  where `oh` is the weight-3 indicator of the target triple `Q = {q_1, q_2, q_3}`, the degree-3 partial-derivative
  identity over `F_2` gives `⊕_{q ∈ Q} (D[q, j](u) ⊕ D[q, j](u ⊕ 1_Q)) = x[r, x_1, x_2, x_3, j]` for every `j ∈ [b]`
  (monomials with `|Q ∩ e| ∈ {0, 1, 2}` cancel identically; `e = Q` contributes `(u_2 ⊕ u_3 ⊕ 1) ⊕ (u_1 ⊕ u_3 ⊕ 1) ⊕ (u_1 ⊕ u_2 ⊕ 1) = 1`).
  Selecting `word[c_w]` returns `x[i]` with zero error (`kc = p`).
- **Privacy:** `q_1 = u` and `q_2 = u ⊕ oh` are each marginally uniform over `{0, 1}^{B·m}`, independent of `i` (`kp = p`).

## 3. Exact circuit constructions, gate counts, and §5 kind-3 irredundancy

All four circuits use only 2-input Boolean gates (`B_2`) with **zero standalone NOT gates**.

### 4.1 Preprocess: `G_P,j = 3 · H · m · b · (Q_G − K − m) · (Q_G − K)`

Because the `H = C(B, 3)` triples and `b` word bits partition the raw database `x` into `H · b` pairwise disjoint
`m^3`-bit sub-tensors, `Preprocess_j` runs `H · b` independent copies of `build_preprocess_triple(c, x_wires, m, g)`
(identical to the shared-1D / disjoint-2D construction of accepted `wy-tile-3d` rev 2, `ababe25d`):
1. **Shared Stage 1 (1D line sums, `3 · m^2 · (Q_G − K − m)` XOR gates per `(triple, bit)`):**
   There are `Q_G − K = K · (2^g − 1)` non-empty chunk masks `(ch, mk)` per axis, of which `m = K · g` have Hamming
   weight `1` (raw inputs `x`, `0` gates) and `Q_G − K − m` have weight `≥ 2`. Along each of the 3 axes, for every
   fixed pair of coordinates on the other 2 axes (`m^2` lines), each weight-`≥ 2` mask `mk` is computed by 1 XOR
   `L[ch, mk ^ lsb] ⊕ L[ch, lsb]` (`lsb = mk & -mk`), costing `3 · m^2 · (Q_G − K − m)` XOR gates.
2. **Disjoint Stage 2 (2D plane sums, `3 · m · (Q_G − K − m)^2` XOR gates per `(triple, bit)`):**
   For each of the 3 pair tables `T_{01}, T_{02}, T_{12}` and each coordinate on the 3rd axis (`m` values), whenever
   `|mk_u| = 1` or `|mk_v| = 1` the entry reuses Stage 1 directly (`0` gates, eliminating all cross-pair 1D duplicates!).
   Only pairs with `|mk_u| ≥ 2` AND `|mk_v| ≥ 2` (`(Q_G − K − m)^2` pairs) emit 1 XOR `T[mk_u, mk_v ^ lsb_v] ⊕ T[mk_u, lsb_v]`,
   costing `3 · m · (Q_G − K − m)^2` XOR gates.

Summing Stages 1–2 per `(triple, bit)` and multiplying by `H · b`:

    G_P,j = H · b · (3 · m^2 · (Q_G − K − m) + 3 · m · (Q_G − K − m)^2)
          = 3 · H · m · b · (Q_G − K − m) · (Q_G − K).

**Global §5 kind-3 irredundancy:** Every wire (input or gate) inside `build_preprocess_triple` computes the XOR of a
strictly distinct non-empty Cartesian product `U_0 × U_1 × U_2 ⊆ [m]^3` over that `(triple, bit)`'s independent raw
database variables `x`: raw inputs have `(|U_0|, |U_1|, |U_2|) = (1, 1, 1)`, Stage 1 wires have one coordinate of size
`≥ 2` and two of size `1`, and Stage 2 wires have two coordinates of size `≥ 2` and one of size `1`. Across different
`(triple, bit)` pairs, the variable sets are pairwise disjoint. Thus no two wires anywhere in `Preprocess_j` compute
the same or complementary function (mechanically asserted on `m = 4, g = 2` and `m = 6, g = 3` in `costs.small_case_test()`).

### 4.2 Query: `G_Q = U(B, 3) + (4·B − 9)·t + B · GDec(t) + B · m`

Identical to `wy-kb3` (`build_query(B, t)` in `costs.py`):
1. **Uniform structural colex unranking `build_unrank_state(B, 3)` (`U(B, 3)` gates, `0` extra control gates, `0` NOTs):**
   Exposes `(active_lits, T_pre)` where `T_pre[p] = (τ_2, τ_3)` holds the exact remaining-weight state literals
   `([t* = 2], [t* = 3])` before step `p`. The whole-range `(I1)–(I3)` induction proof holds for all `B ≥ 6`:
   - *Base `p = B − 1`:* `t* = 3, τ_3 = 1, s_bus = r* = s_0 ∈ [0, C(B, 3)) = I_3, P_3 = ∅`.
   - *Bus trim, carry chain, Rule 3 (`hi_j ≥ cap` 3-case upper-prefix proof), Rule 5 (interval exclusion via exact
     `_max_masked_on_interval` and `t = 1` dominance):* preserves `active_lits[p] = [p ∈ T_{s_0}]` and `τ'_t = [t*' = t]` (I1).
   - *Rule 4b uniqueness & at-most-one-active-shift:* At any `(p, t)` with `rem_cap = C(p, t − 1) = cap − c > 1`
     (`rem_w = ⌈log₂ rem_cap⌉`), `low = c mod 2^j > 0` and `s_min + 2^j ≥ cap` (`s_min = c − low + 2^j < c + 2^j`)
     force `c + 2^{j+1} > cap = c + rem_cap > c + 2^{rem_w − 1}`, so `j = rem_w − 1` is the **unique** bit that can
     ever satisfy `_check_multistep_r4b`. On a take (`t* ≥ 2, p ∈ T_{s_0}`, `y = r* − c < 2^{r_{t*}}`):
     - *Case 1 (unshifted `s_lo = r*`, or dropped old shift `j_1 ≥ r_{t*}`):* Every updated bit `j < r_{t*} ≤ j_1` has
       `s_j = r*_j` and `c_j(s_lo) = c_j(r*)` exactly, while `j_1 ≥ r_{t*}` vanishes mod `2^{r_{t*}}` at `p − 1`.
       Non-folded bits yield `ns[j] = y_j`; at `j = r_{t*} − 1`, `c_j = 1` gives `y_j` and `c_j = 0` gives
       `s'_lo = y + 2^j` (single active shift, verified forced-take chain, and 3-case `r4b_msb_only` exactness).
     - *Case 2 (retained old shift `j_1 < r_{t*}`):* `0 < c ≤ r* < 2^{j_1}` forces `y < 2^{j_1}`, `r*_u = c_u = 0`,
       `k_u = 1`, and `c_u(s_lo) = 1` for all `u ≥ j_1`. Bits `j < j_1` are never folded (`ns[j] = y_j`); bit `j = j_1`
       leaves `ns[j_1] = s_{j_1} = 1 = (y + 2^{j_1})_{j_1}` under both normal update and Rule-4b (`k_{j_1} = 1`, no-op);
       bits `j > j_1` have Rule 4b blocked (`rule4b_pend_skip`) and normal update leaves `ns[j] = 0 = (y + 2^{j_1})_j`.
       Thus `s'_bus mod 2^{r_{t*}} = y + 2^{j_1}` (exact same single shift).
   - *Sound interval propagation (`new_bus_iv`):* Stay (`r* < c`) only occurs on unshifted `s_lo = r*`; take uses
     `hi_cap = 2^{w_{ab}} − 1` when `P_{t+1} ≠ ∅`; on bits `< r_{ab}` (`sr = 2^{r_{ab}}`), `_shift_blk` covers unshifted
     and dropped shifts (`(s_lo − c_{ab}) mod sr = y`, plus `y + 2^{sj}` for `sj ∈ shifts_in`) as well as retained
     shifts (`(r* − c_{ab}) + 2^{j_1} = (s_lo − c_{ab}) mod sr` directly in `[ylo, yhi]`), widening only via sound hulls. ∎
   - Every `τ_2` (`1 ≤ p ≤ B − 3`) and `τ_3` (`2 ≤ p ≤ B − 2`) is non-constant for all `B ≥ 6` and already used inside
     `build_unrank_state`, adding `0` extra gates (`c.size(all_roots) == c.size(active_roots)`).
2. **Per-block offset routing (`(4·B − 9)·t` gates):** `d12, d13, d23` (`3t` gates) + `2t` at `p = 1`, `4t` at
   `2 ≤ p ≤ B − 3`, `2t` at `p = B − 2` (`0` gates at `p = 0, B − 1`), absorbing polarities via `_and_lit`/`_xor_lit`.
3. **Recursive gated decoders (`B · GDec(t)` gates):** `GDec(1) = 2`, `GDec(t) = GDec(⌊t/2⌋) + Dec_pow2(⌈t/2⌉) + 2^t`.
4. **Masking (`B · m` gates):** `q_2 = u ⊕ oh`.

`costs.small_case_test()` exhaustively verifies BOTH colex-membership outputs (`member_lits` and `T_pre` vs
`colex_subsets(B, 3)`) AND `(I1)–(I3)` at `B ∈ {6, 7, 8, 9, 10, 12, 15, 16}` AND headline `B = 32` (`4,960` ranks,
100% branch coverage including `iv_hull_collapse` and `block_hull_collapse`), restricted ODCs on `Query_ind(B, t)` and
headline `build_unrank_state(32, 3)`, and global non-descendant irredundancy on all non-unrank gates and `GDec(1..8)`.

### 4.3 Answer: `G_A,j = B · m · b · (C(B − 1, 2) · K^2 − 1)`

For each of the `B · m · b` output bits `(p, x_p, j)`, `build_answer_tiled` sums the `C(B − 1, 2) · K^2` fetched slice
bits (from all `C(B − 1, 2)` pair tables `{a, b_p}` with `p ∉ {a, b_p}` and all `K^2` chunk pairs `(c_a, c_b) ∈ [K]^2`)
using `C(B − 1, 2) · K^2 − 1` XOR gates (`0` address gates, `0` server MUX gates, `0` NOT gates). Because the
`C(B − 1, 2) · K^2` fetched slice bits for fixed `(p, x_p, j)` depend on pairwise disjoint subsets of raw database
variables `x` (indexed by distinct `(triple, chunk_a, chunk_b)`), and different `(p, x_p, j)` outputs use disjoint
coordinates/word bits, every gate in `Answer_j` computes a strictly distinct non-empty linear form over `x` (on any
query with non-zero chunks, e.g., `u = 1^{B·m}`), proving global §5 kind-3 irredundancy.

### 4.4 Reconstruct: `G_R = 3·B·m·b + 2·b − 3`

`build_reconstruct_tiled` runs `b` parallel XOR-first indicator accumulators (`b · (3·B·m − 1)` gates) feeding the
`3·(b − 1)`-gate binary MUX tree `M(b, 1)` on `c_w` (`G_R = b(3·B·m − 1) + 3(b − 1) = 3·B·m·b + 2·b − 3`, `0` NOTs).

**Global honest-execution non-descendant wire-replacement proof (`rules.md` §5 kind 3) for all `B ≥ 6, t ≥ 2, s ≥ 0`:**
- *Stage 1 (`d[q, j], p[q, j], acc[q, j]` for each word bit `j ∈ [b]`):* Fixing `c_w = j` makes every gate in copy `j`
  observable at `out` identically to the `b = 1` circuit (`wy-kb3`), while setting all database bits outside word bit
  `j` to `0` makes all wires of copies `j' ≠ j` equal `0` identically (separating copy `j` from every wire of copies
  `j' ≠ j` as well as `c_w` bits). Inside copy `j`, setting `x = 0` rules out `1`, all `oh[r], ¬oh[r]`, and all negated
  non-`oh` wires; for every `q ∈ [B·m]` and every non-descendant wire `w ∈ {a_1[r, j], a_2[r, j], d[r, j], p[r, j], acc[r, j]}`,
  the explicit single-bit-database witnesses (`u = 0` vs `u = 1_Q` for `a_1, a_2`; triple omitting `r` for `d[r], p[r]`;
  shifted offset `x_q ⊕ 1` for `p[q]` vs `a_1[q], a_2[q], d[q]`; complementary triple omitting `p_q` for `d[q]/p[q]` vs
  `acc[r]`; and the 3-case triple witness for `acc[q]` vs `acc[r]` (`r < q`)) separate every gate from every
  non-descendant wire!
- *Stage 2 (`M(b, 1)` MUX tree):* Fixing any target triple and varying the `b` independent target word bits
  `(x[tgt, 0], …, x[tgt, b − 1]) ∈ {0, 1}^b` and `c_w ∈ [b]` realizes all `{0, 1}^b × [b]` inputs to `M(b, 1)` on
  honest executions, where every MUX gate `(d, m, o)` is uniquely determined on disjoint subtrees.

`costs.small_case_test()` mechanically verifies global non-descendant wire-replacement irredundancy for **all `145`
gates** of `build_reconstruct_tiled` on honest executions of `K_6^(3), m = 4, b = 2, g = 2`!

## 5. Exact evaluation of headline point `k32_t6s3_g8` at `n = 10^{10}` (`pad`, `rules.md` §5.1)

Set `B = 32, t = 6, s = 3, g = 8` (`m = 64`, `b = 8`, `K = 64 / 8 = 8`, `Q_G = 8 · 2^8 = 2,048`, `H = C(32, 3) = 4,960`,
`P_pairs = C(32, 2) = 496`, `C(31, 2) = 465`):
- `n_0 = 4,960 · 64^3 · 8 = 4,960 · 262,144 · 8 = 10,401,873,920 ≥ 10^{10}` (`pad` applies directly with `0` conversion overhead).
- `eb = (32 − 2) · 64 · 8 = 30 · 512 = 15,360 ≤ 32,768`, so `r_blk = ⌈15,360 / 32,768⌉ = 1`.
- `S = 496 · 2,048^2 · 1 · 32,768 = 496 · 4,194,304 · 32,768 = 68,169,720,922,112` (`5·10^9 ≤ S ≤ 10^{14}`).
- `R = B_blk = 496 · 8^2 · 1 = 496 · 64 = 31,744`; `U = 31,744 · 15,360 = 487,587,840 ≤ 32,768 · 31,744 = 1,040,187,392`.
- `G_A = 32 · 64 · 8 · (465 · 64 − 1) = 16,384 · 29,759 = 487,571,456`.
- `W = 32,768 · 31,744 + 487,571,456 = 1,040,187,392 + 487,571,456 = 1,527,758,848`.
- `C_q = 32 · 64 = 2,048`; `C_a = 32 · 64 · 8 = 16,384`; `C = 2,048 + 16,384 = 18,432`.
- `G_P = 3 · 4,960 · 64 · 8 · (2,048 − 8 − 64) · (2,048 − 8) = 7,618,560 · 1,976 · 2,040 = 30,710,720,102,400`.
- `P = S + G_P = 68,169,720,922,112 + 30,710,720,102,400 = 98,880,441,024,512`.
- `Dec_pow2(3) = 0 + 4 + 8 = 12`, `GDec(3) = 2 + 4 + 8 = 14`, `GDec(6) = GDec(3) + Dec_pow2(3) + 64 = 14 + 12 + 64 = 90`.
- `U(32, 3) = 1,081`; `(4·32 − 9)·6 = 119 · 6 = 714`; `32 · 90 = 2,880`;
  `G_Q = 1,081 + 714 + 2,880 + 2,048 = 6,723`.
- `G_R = 3 · 32 · 64 · 8 + 2 · 8 − 3 = 49,152 + 16 − 3 = 49,165`.
- `L = 6,723 + 49,165 = 55,888`.
- `W · C = 1,527,758,848 · 18,432 = 28,159,651,086,336` (`2.8160 × 10^{13}`).
- `W · L = 1,527,758,848 · 55,888 = 85,383,386,497,024` (`8.5383 × 10^{13}`).

## 6. Native points

`costs.py` declares `k32_t6s3_g8` (headline), `k63_t5s3_g8`, and `k26_t6s4_g8`, with no direct sums nominated.

## 7. Relation to published work

- **Source.** Unifies our accepted 2D-tiled `K_6^(3)` Woodruff–Yekhanin PIR (`wy-tile-3d` rev 2, `ababe25d`) with
  our complete-hypergraph `K_B^(3)` unrank-state Query (`wy-kb3`) and uniform structural colex unranking (`e6afb18a`).
- **What is new here.** Scaling 2D bilinear chunk tiling from `K_6^(3)` (`C(6, 3) / (6^3/6) = 55.6%` cubic density)
  to `K_{32}^(3)` (`C(32, 3) / (32^3/6) = 90.8%` cubic density) with uniform 8-bit chunks (`m = 64, b = 8, g = 8, K = 8`,
  `Q_G = 2,048 = 2^{11}`) slashes communication `C` by **63.6%** (`50,688 → 18,432`), client work `L` by **63.0%**
  (`151,096 → 55,888`), storage `S` by **24.7%** (`90.48T → 68.17T`), and preprocessing `P` by **44.7%** (`178.88T → 98.88T`),
  achieving **new `#1` records on both `W · C` (`2.816 × 10^{13}`, `−32.8%` vs `ababe25d`!) and `W · L`
  (`8.538 × 10^{13}`, `−31.6%` vs `ababe25d`!)** with perfect correctness and perfect privacy.
