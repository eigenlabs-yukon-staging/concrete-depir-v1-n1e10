# Half-Space-Plus-Middle-Layers Finite-Difference Two-Server PIR (`fd-halfspace-plus`)

## 0. Theorem and exact cost formulas

**Theorem.** For every odd integer `D ≥ 5` and `δ ∈ {0, 1}` (putting `m = 2·D + 1 + 2·δ`, `r = (D − 1)/2`,
`V(m, r) = Σ_{j=0..r} C(m, j)`, and 4 KiB block width `w = 32,768`), there is a two-server information-theoretic PIR
scheme (`fd-halfspace-plus`) for databases of `n_0 = w · C(m, D)` bits with:
- **Perfect correctness** (`ε_c = 0`, `kc = p`) and **perfect one-server privacy** (`ε_p = 0`, `kp = p`),
- **Stored block count `M(D, δ)`:**
  - `δ = 0` (`m = 2·D + 1`): `M(D, 0) = 2^{m − 1} + C(m, D) = 2^{2D} + C(2D + 1, D)`,
  - `δ = 1` (`m = 2·D + 3`): `M(D, 1) = 2^{m − 1} + C(m, D + 1) + C(m, D) = 2^{2D + 2} + C(2D + 3, D + 1) + C(2D + 3, D)`,
- **Identical per-server quantities** (`j ∈ {1, 2}`):
  - `S_j = w · M(D, δ)`, `R_j = B_j = V(m, r)`, `U_j = w · V(m, r)`,
  - `G_A,j = A_plus(D, δ)` (exact procedure-defined gate count of the zero-NOT, trie-shared, exact-carry address
    circuit `build_answer_plus(D, δ)` in `costs.py`: `A_plus(9, 0) = 1,621,034` for `m19D9`, `A_plus(5, 1) = 24,218`
    for `m13D5`; small cases `A_plus(3, 0) = 531`, `A_plus(5, 0) = 10,082`, `A_plus(3, 1) = 1,721`),
  - `G_P,j = w · Z_plus(D, δ)`, where `Z_plus(D, δ) = D · (M(D, δ) − C(m, D)) = D · Σ_{j=D+1..m} C(m, j)` is the exact
    1-bit truncated Möbius transform XOR gate count (`Z_plus(9, 0) = 9 · 2^{18} = 2,359,296`,
    `Z_plus(5, 1) = 5 · (2^{12} + C(13, 6)) = 29,060`),
  - `C_q,j = m`, `C_a,j = w · V(m, r)`,
- **Client gate counts:**
  - `G_Q = Q_plus(D, δ) = U(m, D) + m` (exact gate count of `build_query(D, δ)` in `costs.py`: `Q_plus(9, 0) = 1,589`,
    `Q_plus(5, 1) = 458`),
  - `G_R = Σ_{s=2..r} C(m, s) + 2·Pyr_plus(D, δ) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1)`, where
    `Pyr_plus(D, δ) = 14·r^2 + (16 + 12·δ)·r + (2 + 2·δ) + 2 · Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1) · (2·min(r − s, m − 1 − p) + 1)`
    (`Pyr_plus(3, 0) = 46`, `Pyr_plus(5, 0) = 262`, `Pyr_plus(9, 0) = 14,984`, `Pyr_plus(3, 1) = 64`, `Pyr_plus(5, 1) = 346`).

**Headline direct sum at `n = 10^{10}` bits (`3 × m19D9 + 22 × m13D5`, `rules.md` §5.3):**
- **`W = 566,777,274`**, **`S = 39,968,571,392`** (`3.9969n ≤ 4.0n`), **`C = 561,381,408`**, **`L = 2,247,322,507`**,
  **`P = 292,846,043,136`**.

## 1. Construction

### 1.1 Multilinear polynomial & half-space-plus-middle-layers table

Index the `N = C(m, D)` database blocks `x[S] ∈ {0, 1}^w` (`S ⊆ [m], |S| = D`) in colexicographic order
(`rank_colex(S) ∈ [0, N)`), so target bit `i = c + w · s` (`c ∈ [w], s ∈ [N]`) splits by free binary wiring. Define
the vector-valued degree-`D` multilinear polynomial `f : {0, 1}^m → {0, 1}^w`:

    f(y) = ⊕_{S ⊆ supp(y), |S| = D} x[S].

Notice `f(y) = 0^w` identically whenever `|y| < D`, and `f(y) = x[supp(y)]` whenever `|y| = D`. For `m = 2D + 1 + 2δ`
(`δ ∈ {0, 1}`):
1. **Upper half-space `{y ∈ {0, 1}^m : |y| ≥ D + 1 + δ}` (exact size `2^{m − 1}`):**
   Since `|y| + |¬y| = 2D + 1 + 2δ`, every complementary pair `{y, ¬y}` has exactly one member with weight `≥ D + 1 + δ`
   and one with weight `≤ D + δ`. Thus the complement-folding map
   `φ(y) = (y_0 XNOR y_{m−1}, …, y_{m−2} XNOR y_{m−1}) ∈ {0, 1}^{m − 1}` (which satisfies `φ(y) = φ(¬y)` and is
   2-to-1 on `{0, 1}^m`) restricts to a **bijection** from `{y : |y| ≥ D + 1 + δ}` onto `[0, 2^{m − 1})`. Each server
   stores `T_half[φ(y)] = f(y)` (`2^{m − 1}` 4 KiB blocks).
2. **Middle layer(s) `T_mid`:**
   - **Case `δ = 0` (`m = 2D + 1`):** Layer `{y : |y| = D}` has size `C(m, D) < 2^{m − 1}` and is stored verbatim at
     `T_mid[rank_colex(y)] = f(y) = x[supp(y)]` (`0` preprocessing gates).
   - **Case `δ = 1` (`m = 2D + 3`):** Two middle layers are stored contiguously in `T_mid` of length
     `C(m, D + 1) + C(m, D) = C(m + 1, D + 1)`:
     - Layer `{y : |y| = D + 1}` at `T_mid[rank_colex(y)] = f(y)` (`[0, C(m, D + 1))`),
     - Layer `{y : |y| = D}` verbatim at `T_mid[C(m, D + 1) + rank_colex(y)] = x[supp(y)]`
       (`[C(m, D + 1), C(m, D + 1) + C(m, D))`, `0` preprocessing gates).
     **Strict `(m − 1)`-bit packing bound (`C(m + 1, D + 1) < 2^{m − 1}` for all `D ≥ 3`):**
     At `D = 3` (`m = 9`), `C(10, 4) = 210 < 256 = 2^8`. For any `D ≥ 3`,
     `C(2D + 6, D + 2) / C(2D + 4, D + 1) = (2D + 6)(2D + 5) / ((D + 2)(D + 4)) = 4 − 2(D + 1)/((D + 2)(D + 4)) < 4`,
     so induction on `D` gives `C(2D + 4, D + 1) < 2^{2D + 2} = 2^{m − 1}` for every `D ≥ 3`. Hence every `T_mid`
     offset fits strictly inside `m − 1` low bits!

Pack the combined table `T = T_half ∥ T_mid` of `M(D, δ)` 4 KiB blocks (`S_j = w · M(D, δ)`) with `m`-bit block
address `addr(y) = (hi(y), lo(y))`:
- For `δ = 0`: `(1, rank_colex(y))` if `|y| = D`; else `(0, φ(y))`.
- For `δ = 1`: `(1, rank_colex(y))` if `|y| = D + 1`; `(1, C(m, D + 1) + rank_colex(y))` if `|y| = D`; else `(0, φ(y))`.
Whenever `|y| < D`, `addr(y) = (0, φ(y))` indexes the valid in-range block `T_half[φ(y)] = f(¬y)` and is masked to `0`
on the client by `g_j[E] = [|y| ≥ D]`.

### 1.2 Protocol

- **Preprocess (`Preprocess_1, Preprocess_2`):** Both servers compute `T_half` (and for `δ = 1`, the layer `|y| = D + 1`
  of `T_mid`) via the truncated Möbius transform (`w · Z_plus(D, δ)` XOR gates) and store the layer `|y| = D` (`x`)
  verbatim (`0` gates).
- **Query (`Query(i; z)`):** On `i = (c, s)` and uniform `z ∈ {0, 1}^m`, compute `v = 1_S ∈ {0, 1}^m` (where `S` is
  the `s`-th `D`-subset in colex order), send `q_1 = z` to server 1 (free wiring) and `q_2 = z ⊕ v` to server 2
  (`C_q,j = m`), and keep `(v, q_1, q_2, c)` as local state.
- **Answer (`Answer_j(q_j)`):** Server `j` computes all `V(m, r)` `m`-bit addresses `addr(q_j ⊕ 1_E)` (`|E| ≤ r`) via
  `build_answer_plus(D, δ)` (`G_A,j = A_plus(D, δ)` gates, `0` NOTs), reads those `V(m, r)` distinct 4 KiB blocks, and
  returns them directly (`R_j = B_j = V(m, r)`, `U_j = C_a,j = w · V(m, r)`).
- **Reconstruct (`Reconstruct`):** For each `E` (`|E| ≤ r`) and `j ∈ {1, 2}`, compute `π_E = ⋀_{p ∈ E} v_p` and
  `g_j[E] = [|q_j ⊕ 1_E| ≥ D]`, accumulate `out_blk = ⊕_{|E| ≤ r} π_E · (g_1[E]·a_1[E] ⊕ g_2[E]·a_2[E])`, and select
  bit `c` via the `3·(w − 1)`-gate MUX tree `M(w, 1)`.

## 2. Correctness (`ε_c = 0`) and pairwise-distinct reads (`B_j = R_j = V(m, r)`)

- **Pairwise-distinct addresses on every `q_j ∈ {0, 1}^m`:** Take distinct subsets `E, E' ⊆ [m]` with `|E|, |E'| ≤ r`,
  and let `y = q_j ⊕ 1_E`, `y' = q_j ⊕ 1_{E'}`. Then `y ⊕ y' = 1_{E Δ E'}` has
  `1 ≤ |E Δ E'| ≤ 2r = D − 1 < 2D + 1 + 2δ = m`, so `y ≠ y'` and `y ≠ ¬y'`.
  - If both `y, y'` lie in the middle layer(s) (`|y|, |y'| ∈ [D, D + δ]`): both have `hi = 1`; their `lo` values map
    bijectively to disjoint intervals (`[0, C(m, D))` for `δ = 0`; `[0, C(m, D + 1))` and `[C(m, D + 1), C(m, D + 1) + C(m, D))`
    for `δ = 1`), so `y ≠ y' ⇒ lo(y) ≠ lo(y')`.
  - If exactly one lies in the middle layer(s): their MSB `hi` differs (`1 ≠ 0`).
  - If neither lies in the middle layer(s): both have `hi = 0` and `φ(y) ≠ φ(y')` (since `φ(y) = φ(y') ⇔ y ∈ {y', ¬y'}`).
  Hence all `V(m, r)` read addresses are statically pairwise distinct on every `q_j` (`B_j = R_j = V(m, r)`).
- **Exact finite-difference recovery:** For every `y = q_j ⊕ 1_E`: if `|y| ≥ D`, then `T[addr(y)] = f(y)` and
  `g_j[E] = 1`; if `|y| < D`, then `g_j[E] = 0 = f(y)`. Thus `g_j[E] · a_j[E] = f(q_j ⊕ 1_E)` identically, so

      out_blk = ⊕_{E ⊆ S, |E| ≤ r} (f(z ⊕ 1_E) ⊕ f(z ⊕ 1_S ⊕ 1_E)).

  Since `D = 2r + 1` is odd, `E ↦ S \ E` pairs `{E ⊆ S : |E| ≤ r}` bijectively with `{E' ⊆ S : |E'| ≥ r + 1}`, so
  `out_blk = ⊕_{E ⊆ S} f(z ⊕ 1_E) = Δ_S f(z) = x[S]` identically. Selecting bit `c` returns `x[S][c] = x[i]`.

## 3. Privacy (`ε_p = 0`)

`q_1 = z` is uniform on `{0, 1}^m`, and `q_2 = z ⊕ 1_S` is also uniform on `{0, 1}^m` for every target `i`. Thus
`ε_p = 0` (`kp = p`).

## 4. Exact circuit constructions, gate counts, and §5 kind-3 irredundancy

All four circuits use only 2-input Boolean gates (`B_2`) with **zero standalone NOT gates**.

### 4.1 Preprocess: `G_P,j = w · D · (M(D, δ) − C(m, D))`

Each bit plane runs the `m`-stage truncated Möbius transform (`build_preprocess_1bit(D, δ)` in `costs.py`) starting
from `A^{(0)}[y] = x[supp(y)]` for `|y| = D` and `A^{(0)}[y] = 0` otherwise. At stage `i = 0, …, m − 1`, for every `y`
with `y_i = 1` and `|y| ≥ D + 1`, `A^{(i+1)}[y] = A^{(i)}[y] ⊕ A^{(i)}[y ⊕ e_i]` (free wire copy if either operand
is structurally zero).
- **Exact gate count `Z_plus(D, δ) = D · Σ_{j=D+1..m} C(m, j) = D · (M(D, δ) − C(m, D))`:**
  Before stage `i`, `A^{(i)}[v]` holds `⊕_{S ⊆ supp(v), |S| = D, S ∩ {i..m−1} = v ∩ {i..m−1}} x[S]`, which is non-zero
  iff `|v| ≥ D` and `|v ∩ {i..m−1}| ≤ D`. For `y` with `y_i = 1` and `|y| ≥ D + 1`, `A^{(i)}[y ⊕ e_i]` is always
  non-zero, while `A^{(i)}[y]` is non-zero iff `|y ∩ {i+1..m−1}| ≤ D − 1`. For every `y` with `|y| ≥ D + 1`, **exactly
  the top `D` one-bits** of `y` satisfy `|y ∩ {i+1..m−1}| ≤ D − 1`! The number of vertices with `|y| ≥ D + 1` is
  `2^{2D}` for `δ = 0` and `2^{2D + 2} + C(2D + 3, D + 1)` for `δ = 1`, which equals `M(D, δ) − C(m, D)` in both
  cases. Each receives exactly `D` XOR gates, giving `Z_plus(D, δ) = D · (M(D, δ) − C(m, D))` per bit plane and
  `G_P,j = w · Z_plus(D, δ)` across `w` independent bit planes.
- **Global §5 kind-3 irredundancy:** Every XOR gate `(i, y)` produces the exact non-empty linear support
  `Supp(i, y) = {S ⊆ supp(y) : |S| = D, S ∩ {i+1..m−1} = y ∩ {i+1..m−1}}` (combining two strictly disjoint non-empty
  supports `S ∋ i` and `S ∌ i`, so `|Supp(i, y)| ≥ 2`). Moreover, `Supp(i, y)` uniquely determines BOTH `y` (as
  `⋃_{S ∈ Supp(i, y)} S`) AND `i` (as the largest index `u ∈ y` outside `⋂_{S ∈ Supp(i, y)} S`). Thus every input and
  gate wire computes a strictly distinct non-empty linear form over the independent database bits `x` (mechanically
  verified for `(3, 0), (5, 0), (3, 1),` and production `(5, 1)` [`29,060` XOR gates] in `costs.small_case_test()`).

### 4.2 Answer: `G_A,j = A_plus(D, δ)` (trie-shared, exact-carry address generator, `0` NOTs)

`build_answer_plus(D, δ)` computes all `V(m, r)` `m`-bit read addresses `addr(q_j ⊕ 1_E)` (`|E| ≤ r`) in a single
shared signed-literal DAG (`_lgate` absorbs all internal negations into 2-input gate tables, `0` standalone NOTs):
1. **Shared half-space base (`m − 1` gates):** `base0[p] = q_p XNOR q_{m−1}` (`0 ≤ p ≤ m − 2`), giving
   `φ(q ⊕ 1_E)[p] = (base0[p], 1[p ∈ E] ⊕ 1[m − 1 ∈ E])` in `0` extra gates.
2. **Canonical shared prefix weight DP `eq[p][A*][k]`:** Canonicalizes `A* = A` if `0 ∉ A` else `A^c` (flipping
   `k ↦ p − k`), memoized across all `E` in a single DAG (`p = 2, k = 1` uses 1-gate `q_0 ⊕ y_1`; `k = 0, p` use
   1-gate AND; otherwise `t_1 ∨ t_0`). This directly yields `is_D(E) = eq[m][E][D] = [|y| = D]`.
3. **Relaxed `(D + 1)`-indicator `get_d1_relaxed(p, A)` (for `δ = 1`):**
   Define recursively for `p ≥ D + 1`:
   - Base `p = D + 1`: `get_d1_relaxed(D + 1, A) = eq[D][A_prev][D] = [|y[0..D−1]| = D]` (omitting the `y_D` AND gate).
   - Step `p > D + 1`: `get_d1_relaxed(p, A) = (y_{p−1} ∧ eq[p − 1][A_prev][D]) ∨ (¬y_{p−1} ∧ get_d1_relaxed(p − 1, A_prev))`.
   *Exact soundness lemma:* By induction on `p ≥ D + 1`, `get_d1_relaxed(p, A) = [|y[0..p−1]| = D + 1] ∨ [y[0..p−1] = 1_{\{0..D−1\}}]`:
   at `p = D + 1`, `|y[0..D−1]| = D` holds iff either `|y[0..D]| = D + 1` (`y_D = 1`) or `y[0..D] = 1_{\{0..D−1\}}`
   (`y_D = 0`); at `p > D + 1`, the first disjunct holds iff `y_{p−1} = 1` and `|y[0..p−2]| = D` (giving `|y[0..p−1]| = D + 1`),
   while the second holds iff `y_{p−1} = 0` and (by IH) either `|y[0..p−2]| = D + 1` (giving `|y[0..p−1]| = D + 1`) or
   `y[0..p−2] = 1_{\{0..D−1\}}` (giving `y[0..p−1] = 1_{\{0..D−1\}}`). At `p = m`, the unique extra minterm
   `y = 1_{\{0..D−1\}}` has weight `D`, so it is already implied by `is_D = [|y| = D]`, yielding the exact identity:

       is_mid(E) = is_D(E) ∨ get_d1_relaxed(m, E) ≡ [|y| ∈ {D, D + 1}],

   while eliminating the otherwise ODC-removable base-case `y_D` AND gate!
4. **Trie-shared exact-carry colex rank accumulator `S[p][A]`:**
   - *Base `p = 3` (`2` gates per `A` on `{0, 1, 2}`):* `S_3[0] = (y_0 ⊕ y_1) ∧ (y_1 ⊕ y_2)`, `S_3[1] = ¬y_0 ∧ y_2`
     (exact `rank_colex` for every weight on `{0, 1, 2}`).
   - *Exact Pascal-identity step `p = 4, …, m`:* Because `rk = S[m][E]` is only observed when `|y| ∈ [D, D + δ]`, every
     observable input satisfies `|y[0..p−1]| ∈ [max(0, D − (m − p)), min(p, D + δ)]`, so step `p` includes
     `k ∈ [max(1, D − (m − p)), min(p − 1, D + δ)]`. By Pascal's identity, on every prefix length `p − 1` and weight
     `w`, colex ranks cover `[0, C(p − 1, w) − 1]` contiguously. `analyze_adder_step(p, D, δ)` computes the exact set
     `combos[i] ⊆ {0, 1}^3` of achievable `(a_i, b_i, c_{in,i})` triples across all observable `(S_{p−1}, term_p)`
     pairs, and `_exact_add_step` emits the minimal exact carry-out circuit matching `maj(a_i, b_i, c_{in,i})` on every
     reachable triple (`add_no_c`, `add_no_b`, `add_no_cout`, `add_cout_c`, `add_cout_ab_or_c`, `add_cout_axb_c`,
     `add_cout_a_boc`, `add_cout_b_aoc`, `add_full_adder`).
5. **Conditional layer-`D` offset adder (`δ = 1` only) and final address MUX:**
   - For `δ = 0`, `mid_lo = rk` (`w_rank = ⌈log₂ C(m, D)⌉` bits), and `hi = is_D`.
   - For `δ = 1`, `mid_lo = rk + is_D · C(m, D + 1)` via `_exact_add_step` with exact reachability `off_info`: when
     `|y| = D + 1`, `is_D = 0` and `rk ∈ [0, C(m, D + 1) − 1]`, so `mid_lo = rk`; when `|y| = D`, `is_D = 1` and
     `rk ∈ [0, C(m, D) − 1]`, so `mid_lo = rk + C(m, D + 1) ∈ [C(m, D + 1), C(m, D + 1) + C(m, D) − 1] < 2^{m − 1}`;
     and `hi = is_mid`.
   - For each `p ∈ [0, m − 2]`: if `mid_lo[p]` is structurally `0`, `lo[p] = ¬hi ∧ φ_p` (1 gate); else
     `lo[p] = φ_p ⊕ (hi ∧ (mid_lo[p] ⊕ φ_p))` (3 gates), with `allow_neg_out = False` (`0` NOTs).

`costs.small_case_test()` exhaustively verifies functional correctness, pairwise-distinct addresses, zero NOTs, and
**zero restricted ODCs (`const = 0, own = 0, not = 0`)** across ALL `2^m` queries for `(3, 0)` (`531` gates), `(5, 0)`
(`10,082` gates), `(3, 1)` (`1,721` gates), AND the **actual production `m13D5` circuit `(5, 1)`** (`24,218` gates
across ALL `8,192` queries × ALL `92` masks!), plus sampled checks on `m19D9` (`1,621,034` gates) with 100% branch
coverage (`branches_covered = true`).

### 4.3 Query: `G_Q = Q_plus(D, δ) = U(m, D) + m`

`build_query(D, δ)` unranks the target `D`-subset `S ⊆ [m]` directly via the uniform structural colex unranking
circuit `build_unrank(c, s_w, m, D)` (`U(m, D)` gates) and computes `q_2 = z ⊕ 1_S` (`m` XOR/XNOR gates, absorbing any
trailing NOT on `v_p` with `0` standalone NOTs).

**Whole-range proof of simulation invariants (I1)–(I3) for `build_unrank(m, D)` (all `m ≥ 2D + 1`, odd `D ≥ 3`):**
For any valid rank `s_0 ∈ [0, C(m, D))`, let `S` be the `s_0`-th `D`-subset in colex order, and at the start of step
`p ∈ {m − 1, …, 0}` let `t* = |S ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Downward
induction on `p = m − 1, …, 0` preserves:
- **(I1)** `τ_t = [t* = t]` identically for every `t ∈ T` and every `p ∈ {m − 1, …, 0}` across all `m, D`.
- **(I2)** If `t* ≥ 1`, letting `s_lo = s_bus mod 2^{w_{t*}}`, at most one Rule-4b shift is active: either `s_lo = r*`
  (unshifted), or `s_lo = r* + 2^{j_1}` for a single `j_1 ∈ P_{t*}` with `j_1 < w_{t*}`, `0 < C(p, t*) ≤ r* < 2^{j_1}`,
  and the forced-take chain invariant holds along `(p − u, t* − u)` until `t* − u = 1` or `j_1 ≥ r_{t* − u}`;
  moreover, whenever `r4b_msb_only[t*] = (w_{t*} − 1, C(p, t*))`, bit `s_{w_{t*} − 1} = [r* ≥ C(p, t*)]`.
- **(I3)** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}`.

*Proof.* Base `p = m − 1` is immediate (`t* = D, τ_D = 1, s_bus = r* = s_0 ∈ [0, C(m, D)) = I_D, P_D = ∅`). Assume
(I1)–(I3) hold at step `p`:
- **Bus trim:** For `t* ≥ 1`, `r* < C(p + 1, t*) ≤ 2^{b_p}`, so reducing `s` mod `2^{b_p}` preserves `r*`, drops any
  shift `j_1 ≥ b_p`, and `mod_iv_c` preserves (I3).
- **Exactness of `c_{w_{t*}} = [r* ≥ C(p, t*)]`:** Let `c = C(p, t*)`, `cap = C(p + 1, t*)`, `w = w_{t*}`.
  - *No skips, unshifted:* `r* + (2^{w+1} − c) ≥ 2^{w+1} ⇔ r* ≥ c`.
  - *Active shift `s_lo = r* + 2^{j_1}`:* `P_{t*} ≠ ∅` disables Rule 3; by (I2), `c ≤ r* < 2^{j_1}`, so
    `c ≤ r* + 2^{j_1} < 2^{j_1 + 1} ≤ 2^w`, giving carry-out `1 = [r* ≥ c]` and exact low carries `c_0, …, c_{j_1}`.
  - *`only_msb_ge`:* By (I2), `s_{w−1} = [r* ≥ c]` directly, and low carries `j < r_{t*}` are computed normally.
  - *Rule 3 (`j ≥ r_{t*}`, `P_{t*} = ∅`, `k_j = 1, c_j = 0`, `hi_j = (c & ¬(2^{j+1} − 1)) | 2^j ≥ cap`):* Comparing
    `r*_hi = r* ≫ (j + 1)` and `c_hi = c ≫ (j + 1)`: (i) `r*_hi > c_hi` forces carry `1` at the highest differing bit
    `h > j`; (ii) `r*_hi = c_hi` forces `r*_j = 0` (else `r* ≥ hi_j ≥ cap > r*`), so `c_j ∨ r*_j = c_j`;
    (iii) `r*_hi < c_hi` forces carry `0` at `h > j`.
- **Soundness of Rule 5 (guard omission):** For `t ≠ t*` with `can_omit = True`, `x = s_bus mod 2^{w_t} ∈ I_{t*} mod 2^{w_t}`:
  under clause (a), omitting OR gates on `M_skip` computes `[x & ¬M_skip ≥ C(p, t)]`, which is `0` since
  `_max_masked_on_interval` upper-bounds `x & ¬M_skip < C(p, t)` (or `max(x) < 2^{w_t − 1}` under `only_msb_ge`);
  under clause (b) (`t = 1, t* ≥ 1`), `c_{w_1} = 1 ⇒ ι_{t*} = 1`, `t = 1` never modifies `s`, and `stay_1 = 0`.
  Hence `v_p = [p ∈ S]` and `τ'_t = [t*' = t]` (preserving (I1)).
- **Exactness of Rules 1, 2, 4b, `only_msb_ge`, at-most-one-active-shift, and interval updates (preserving (I2)–(I3)):**
  At any `(p, t)` with `rem_cap = C(p, t − 1) = cap − c > 1` (`rem_w = ⌈log₂ rem_cap⌉`), **at most one bit `j` can
  satisfy `_check_multistep_r4b(p, t, j, c, cap)` — namely `j = rem_w − 1`**: `low = c mod 2^j > 0` and
  `s_min + 2^j ≥ cap` (`s_min < c + 2^j`) give `c + 2^{j+1} > cap > c + 2^{rem_w − 1}`, so `j ≥ rem_w − 1` while
  `j < min(w_t, rem_w) ≤ rem_w`.
  Assume `t* ≥ 2` and `p ∈ S` (`ι_{t*} = 1`, `r* ≥ c`), so `y = r* − c < C(p, t* − 1) ≤ 2^{r_{t*}}`:
  - **Case 1 (unshifted `s_lo = r*`, or dropped old shift `j_1 ≥ r_{t*}`):** For all `j < min(b_{p−1}, w_{t*}, r_{t*})`,
    `j < r_{t*} ≤ j_1`, so `s_j = r*_j` and `c_j(s_lo) = c_j(r*)` match unshifted subtraction, and any old shift
    `j_1 ≥ r_{t*}` vanishes mod `2^{r_{t*}}`. At the unique possible folded bit `j = r_{t*} − 1`: if `c_j(r*) = 1`,
    `ns[j] = y_j`; if `c_j(r*) = 0`, `y ∈ [lo, hi]` with `hi < 2^j` (`y_j = 0`), producing single active shift
    `s'_lo = y + 2^j` (`j ∈ P'_{t* − 1}`) whose forced-take chain is certified by `_check_multistep_r4b`. When
    `r4b_msb_only[t* − 1]` is set (`j = r_{t*} − 1, P_{t*} = ∅`, no stay into `t* − 1`, `c' = 2^j − low`),
    case-splitting on `(c_j, r* ≫ j)` yields `s'_j = [y ≥ c']` identically.
  - **Case 2 (retained old shift `j_1 < r_{t*}`):** Here `0 < c ≤ r* < 2^{j_1}`, so `y < 2^{j_1}`, `r*_u = c_u = 0`
    and `k_u = c_u(s_lo) = 1` for all `u ≥ j_1`. Bits `j < j_1` are never folded (`ns[j] = y_j`), bit `j = j_1` keeps
    `ns[j_1] = 1`, and bits `j > j_1` have Rule 4b blocked and keep `ns[j] = 0`, yielding `s'_bus mod 2^{r_{t*}} = y + 2^{j_1}`.
  - **Sound interval propagation (`new_bus_iv`, preserving (I3)):** Stay (`r* < c`) only occurs on unshifted executions,
    retained by `[lo, min(hi, c − 1)]`. On take (`t + 1 → t`), `hi_cap = 2^{w_{ab}} − 1` when `P_{t+1} ≠ ∅`, and
    `_shift_blk` soundly covers both unshifted/dropped (`y` and `y + 2^{sj}`) and retained (`(r* − c_{ab}) + 2^{j_1} = (s_lo − c_{ab}) mod 2^{r_{ab}}`) executions. ∎

`costs.small_case_test()` exhaustively verifies BOTH exact colex-membership outputs AND exact invariants `(I1)–(I3)`
across all 13 `UNRANK_SMALL_CASES` (including production `(13, 5)` itself on all `1,287` ranks!) covering 100% of
branches fired in `PARAMS = [(9, 0), (5, 1)]`, exhaustively verifies complete `build_query` on `(3, 0)` (`4,480`),
`(3, 1)` (`43,008`), `(5, 0)` (`946,176`), and production `(5, 1)` (all `1,287` ranks × 4 coins), and `checkers/odc_scan.py`
confirms **zero** removable gates on both `build_query(9, 0)` (`1,589` gates) and `build_query(5, 1)` (`458` gates).

### 4.4 Reconstruct: `G_R = Σ_{s=2..r} C(m, s) + 2·Pyr_plus(D, δ) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1)`

`build_reconstruct` consists of five zero-NOT stages (uniform across `δ ∈ {0, 1}`):
1. **Predicates `π_E = ⋀_{p ∈ E} v_p` (`2 ≤ |E| ≤ r`):** `Σ_{s=2..r} C(m, s)` gates via `_lAND`.
2. **Two threshold pyramids `build_threshold_pyramid_plus(q_j, D, δ)` (`2 · Pyr_plus(D, δ)` gates):**
   - *Pruned 1-bit DP (`14·r^2 + (16 + 12·δ)·r + (2 + 2·δ)` gates):* computes `dp[i][k] = [|q_j[0..i−1]| ≥ k]` for
     `i = 1..m` (`m = 4r + 3 + 2δ`) and `k ∈ [max(1, r + 1 − (m − i)), min(i, 3r + 1)]`. Counting `(i, k)` pairs:
     - `i = 1`: `k = 1` (`0` gates, input `q_0`).
     - `2 ≤ i ≤ 3r + 1`: `k = 1` (`1` OR), `k = i` (`1` AND), `i − 2` interior `k`'s (`2` gates each) →
       `2 · Σ_{i=2}^{3r+1} (i − 1) = 9r^2 + 3r` gates.
     - `3r + 2 ≤ i ≤ 3r + 3 + 2δ` (`2 + 2δ` columns, since `m − (r + 1) + 1 = 3r + 3 + 2δ`): `k = 1` (`1` OR) and
       `k = 2..3r + 1` (`2` gates each) → `(2 + 2δ)(6r + 1) = (12 + 12δ)r + (2 + 2δ)` gates.
     - `i = 3r + 3 + 2δ + u` (`u = 1..r`): `k ∈ [u + 1, 3r + 1]` (`3r + 1 − u` interior cells, `2` gates each) →
       `2 · Σ_{u=1..r} (3r + 1 − u) = 5r^2 + r` gates.
     - Total DP gates: `(9r^2 + 3r) + ((12 + 12δ)r + (2 + 2δ)) + (5r^2 + r) = 14·r^2 + (16 + 12·δ)·r + (2 + 2·δ)`!
   - *Monotone 2-gate pyramid:* for `s = 1..r` and `E = E' ∪ {p}` (`p = max(E)`),
     `F(E, t) = F(E', t + 1) ∨ (¬q_{j, p} ∧ F(E', t − 1))` for `t ∈ [D − rad, D + rad]` (`rad = min(r − s, m − 1 − p)`),
     totaling `2 · Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1) · (2·min(r − s, m − 1 − p) + 1)` gates.
3. **Mask predicates `m_{j, E} = π_E ∧ g_j[E]` (`E ≠ ∅`):** `2 · (V(m, r) − 1)` gates.
4. **Block-level masked XOR accumulation (`w · (4·V(m, r) − 1)` gates):** `3 + 4(V(m, r) − 1) = 4·V(m, r) − 1` gates per bit.
5. **Bit-selection MUX tree `M(w, 1)`:** `3·(w − 1)` gates (`reference_circuits.py`).

**§5 kind-3 irredundancy of `Reconstruct` after composition with `Prep` and `Answer` (all odd `D ≥ 3`, `δ ∈ {0, 1}`, `w = 2^t ≥ 2`):**
Both lemmas of the composed irredundancy proof hold identically for `δ ∈ {0, 1}` because `m = 2D + 1 + 2δ ≥ 2D + 1`:
1. **Universal Single-Monomial Lifting Lemma:** For any `q_j ∈ {0, 1}^m`, `|E| ≤ r`, and `b ∈ [w]`, `y_0 = q_j ⊕ 1_E`
   has effective evaluation vertex `y_eff = y_0` if `|y_0| ≥ D` and `y_eff = y_0 ⊕ 1^m` if `|y_0| < D`. Since
   `|y_0| < D ⇒ |y_0 ⊕ 1^m| = m − |y_0| ≥ D + 2 + 2δ > D`, **`|y_eff| ≥ D` unconditionally**. Choosing any `D`-subset
   `U ⊆ y_eff` and `x = e_{U, b}` yields `a_j[E, b] = 1`, while `x = 0` yields `a_j[E, b] = 0`.
2. **Exact Term-Isolation Lemma:** For any `|E_0| ≤ r`, `j ∈ {1, 2}`, `b ∈ [w]`, and `D`-subset `S ⊇ E_0`, setting
   `(q_j, q_{3−j}) = (1_S ⊕ 1_{E_0}, 1_{E_0})` and `c = b` makes `m_{j, E_0} = 1` the unique active mask across both
   servers (`|q_{3−j} ⊕ 1_{E'}| ≤ 2r = D − 1 < D` on server `3 − j`, and `|q_j ⊕ 1_{E'}| = D − |E_0 Δ E'| < D` for all
   `E' ⊆ S, E' ≠ E_0` on server `j`). Toggling `x` between `0` and `e_{S, b}` isolates every masking AND, term XOR,
   accumulator XOR, MUX gate, `m_{j, E}`, and `π_E`.
3. **Unconditional Composed-Pyramid Isolation Lemma:** For any `q_j ∈ {0, 1}^m`, `D`-subset `S ⊆ [m]`, and non-empty
   `A ⊆ {E' ⊆ S : |E'| ≤ r}`, the set `M_A = {y_eff(q_j ⊕ 1_{E'}) : E' ∈ A}` consists of pairwise distinct vertices of
   weight `≥ D` (`|E' Δ E''| ≤ 2r = D − 1 < m`), partitioned into `P_A` (`y_eff = y`, matching `q_j` on `S^c`) and
   `N_A` (`y_eff = ~y`, matching `~q_j` on `S^c`). Picking `v^*` maximizing `s^* = |v^* ∩ S|` inside a non-empty group
   `G ∈ {P_A, N_A}` and `U = (v^* ∩ S) ∪ R` (`R ⊆ v^* ∩ S^c, |R| = D − s^*`) yields `f_{e_{U, b}}(v^*) = 1` and
   `f_{e_{U, b}}(v) = 0` for all `v ∈ M_A \ {v^*}` (for `v ∈ M_A \ G`, `s^* < D ⇒ R ⊆ v^* ∩ S^c` is disjoint from
   `v ∩ S^c`, while `s^* = D ⇒ |E^*| + |E'| = D > 2r`, impossible!). Hence `⊕_{E' ∈ A} a_j[E', b] = 1`, lifting every
   standalone pyramid observability witness to an honest composed execution!

`costs.small_case_test()` mechanically verifies **zero dead, zero constant, zero own-input, and zero global
non-descendant wire replacements** on the full composed `build_reconstruct(3, δ, w = 2)` circuits for BOTH `δ = 0`
(`171` gates) and `δ = 1` (`227` gates), full end-to-end 2-server PIR correctness on BOTH `(3, 0)` (`8,960` executions)
and `(3, 1)` (`86,016` executions), plus exact `Pyr_plus` gate counts and zero ODCs on `(3, 0), (3, 1)` (global) and
`(5, 0), (5, 1)` (restricted, including production `m13D5`'s `346`-gate pyramid!).

## 5. Exact evaluation of headline direct sum at `n = 10^{10}` (`rules.md` §5.3)

Take `X = m19D9` (`D = 9, δ = 0, m = 19, r = 4`, `C(19, 9) = 92,378`, `n_X = 32,768 · 92,378 = 3,027,042,304`,
`M_X = 2^{18} + 92,378 = 354,522`, `S_X,j = 32,768 · 354,522 = 11,616,976,896`, `V(19, 4) = 5,036`,
`R_X,j = B_X,j = 5,036`, `U_X,j = C_a,X,j = 165,019,648`, `G_A,X,j = A_plus(9, 0) = 1,621,034`,
`Z_plus(9, 0) = 9 · 2^{18} = 2,359,296`, `G_P,X,j = 32,768 · 2,359,296 = 77,309,411,328`, `C_q,X,j = 19`,
`G_Q,X = Q_plus(9, 0) = 1,589`, `Pyr_plus(9, 0) = 14,984`, `G_R,X = 660,189,179`, `kc = p, kp = p`) with `a = 3`, and
`Y = m13D5` (`D = 5, δ = 1, m = 13, r = 2`, `C(13, 5) = 1,287`, `C(13, 6) = 1,716`, `n_Y = 32,768 · 1,287 = 42,172,416`,
`M_Y = 2^{12} + 1,716 + 1,287 = 7,099`, `S_Y,j = 32,768 · 7,099 = 232,620,032`, `V(13, 2) = 92`,
`R_Y,j = B_Y,j = 92`, `U_Y,j = C_a,Y,j = 3,014,656`, `G_A,Y,j = A_plus(5, 1) = 24,218`,
`Z_plus(5, 1) = 5 · (4,096 + 1,716) = 29,060`, `G_P,Y,j = 32,768 · 29,060 = 952,238,080`, `C_q,Y,j = 13`,
`G_Q,Y = Q_plus(5, 1) = 458`, `Pyr_plus(5, 1) = 346`, `G_R,Y = 12,125,109`, `kc = p, kp = p`) with `b = 22`:
- Coverage: `3 · 3,027,042,304 + 22 · 42,172,416 = 9,081,126,912 + 927,793,152 = 10,008,920,064 ≥ 10^{10}`.
- Alignment: both `S_X,j` and `S_Y,j` are exact multiples of `w = 32,768` (`0` alignment gap).
- Per-server totals (`j ∈ {1, 2}`, identical):
  - `S = 3 · 11,616,976,896 + 22 · 232,620,032 = 34,850,930,688 + 5,117,640,704 = 39,968,571,392` (`3.9969n ≤ 4.0n`),
  - `R = 3 · 5,036 + 22 · 92 = 15,108 + 2,024 = 17,132`,
  - `G_A = 3 · 1,621,034 + 22 · 24,218 = 4,863,102 + 532,796 = 5,395,898`,
  - `W = 32,768 · 17,132 + 5,395,898 = 561,381,376 + 5,395,898 = 566,777,274`,
  - `C_q = 19 + 13 = 32`, `C_a = 3 · 165,019,648 + 22 · 3,014,656 = 495,058,944 + 66,322,432 = 561,381,376`,
    `C = 561,381,376 + 32 = 561,381,408`,
  - `G_P = 3 · 77,309,411,328 + 22 · 952,238,080 = 231,928,233,984 + 20,949,237,760 = 252,877,471,744`,
  - `P = S + G_P = 39,968,571,392 + 252,877,471,744 = 292,846,043,136`.
- Client gates (`rules.md` §5.3 via `reference_circuits.py`):
  - `D(10^{10}, 3,027,042,304) = 139`, `E(10^{10}, 9,081,126,912) = 35`, `D(10^{10}, 42,172,416) = 279`,
  - `Sel(X, 3) = 3 · 660,189,179 + 3 · 2 = 1,980,567,543`,
  - `Sel(Y, 22) = 22 · 12,125,109 + 3 · 21 = 266,752,461`,
  - `L = 1,589 + 458 + 139 + 35 + 279 + 1,980,567,543 + 266,752,461 + 3 = 2,247,322,507`.
- Error bounds: `ε_c = max(0, 0) = 0`, `ε_p = 0 + 0 = 0` (`perfect`).

## 6. Native points & nominations

`costs.py` declares `m19D9` (`D = 9, δ = 0`) and `m13D5` (`D = 5, δ = 1`), and nominates the direct sum
`3 × m19D9 + 22 × m13D5` at `n = 10^{10}`.

## 7. Relation to published work

- **Source.** Extends Henzinger–Ragavan odd-degree finite-difference PIR and `fd-halfspace-plus1` (`m = 2D + 1`,
  `δ = 0`, storing the upper half-space `|y| ≥ D + 1` plus middle layer `|y| = D`).
- **What is new here.** Generalizes the half-space-plus-middle-layer family to `δ ∈ {0, 1}` (`m = 2D + 1 + 2δ`),
  packing TWO middle layers `|y| = D + 1` and `|y| = D` alongside the complement-folded upper half-space `|y| ≥ D + 2`
  into `m`-bit addresses (`C(m, D + 1) + C(m, D) = C(m + 1, D + 1) < 2^{m − 1}` for all `D ≥ 3`) via a zero-NOT,
  zero-ODC trie-shared exact-carry address circuit (`build_answer_plus(D, 1)`) featuring the relaxed `(D + 1)`-indicator
  `get_d1_relaxed` (whose unique extra minterm `1_{\{0..D−1\}}` is absorbed by `is_D`, eliminating the base-case `y_D`
  AND ODC) and exact-carry conditional `C(m, D + 1)` offset addition, together with the generalized pruned DP gate
  formula `14·r^2 + (16 + 12·δ)·r + (2 + 2·δ)` and generalized truncated Möbius count `Z_plus(D, δ) = D · (M(D, δ) − C(m, D))`.
  Pairing `3 × m19D9` (`δ = 0`, `S/n_0 = 3.8377`) with `22 × m13D5` (`δ = 1`, `S/n_0 = 5.5159`, `W/n_0 = 0.0721`) packs
  the remaining `918.9M` bits tightly inside `S ≤ 4.0n` (`S = 3.9969n`, `0.089%` capacity overshoot).
