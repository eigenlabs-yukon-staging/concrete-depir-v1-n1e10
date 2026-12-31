# Half-Space-Plus-Middle-Layer Finite-Difference Two-Server PIR (`fd-halfspace-plus1`)

## 0. Theorem and exact cost formulas

**Theorem.** For every odd integer `D ≥ 5` (putting `m = 2·D + 1`, `r = (D − 1)/2`, `V(m, r) = Σ_{j=0..r} C(m, j)`,
and 4 KiB block width `w = 32,768`), there is a two-server information-theoretic PIR scheme (`fd-halfspace-plus1`)
for databases of `n_0 = w · C(m, D)` bits with:
- **Perfect correctness** (`ε_c = 0`, `kc = p`) and **perfect one-server privacy** (`ε_p = 0`, `kp = p`),
- **Identical per-server quantities** (`j ∈ {1, 2}`):
  - `S_j = w · (2^{2D} + C(m, D))`, `R_j = B_j = V(m, r)`, `U_j = w · V(m, r)`,
  - `G_A,j = A_p1(D)` (the exact procedure-defined gate count of the zero-NOT, trie-shared, exact-carry address circuit
    `build_answer_p1(D)` in `costs.py`: `A_p1(3) = 531`, `A_p1(5) = 10,082`, `A_p1(7) = 119,732`, `A_p1(9) = 1,621,034`),
  - `G_P,j = w · D · 2^{2D}` (truncated Möbius transform `Z_p1(D) = D · 2^{2D}` XOR gates per bit plane),
  - `C_q,j = m`, `C_a,j = w · V(m, r)`,
- **Client gate counts:**
  - `G_Q = Q_p1(D) = U(m, D) + m` (exact gate count of `build_query(D)` in `costs.py`: `Q_p1(5) = 311`, `Q_p1(7) = 734`,
    `Q_p1(9) = 1,589`),
  - `G_R = Σ_{s=2..r} C(m, s) + 2·Pyr_p1(D) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1)`, where
    `Pyr_p1(D) = 14·r^2 + 16·r + 2 + 2 · Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1) · (2·min(r − s, m − 1 − p) + 1)`
    (`Pyr_p1(3) = 46`, `Pyr_p1(5) = 262`, `Pyr_p1(7) = 1,798`, `Pyr_p1(9) = 14,984`).

**Headline direct sum at `n = 10^{10}` bits (`3 × m19D9 + 5 × m15D7`, `rules.md` §5.3):**
- **`W = 594,892,546`**, **`S = 38,589,595,648`** (`3.8590n ≤ 4.0n`), **`C = 589,430,818`**, **`L = 2,358,411,873`**, **`P = 289,308,311,552`**.

## 1. Construction

### 1.1 Multilinear polynomial & half-space-plus-middle-layer table

Index the `N = C(m, D)` database blocks `x[S] ∈ {0, 1}^w` (`S ⊆ [m], |S| = D`) in colexicographic order (`rank_colex(S) ∈ [0, N)`),
so target bit `i = c + w · s` (`c ∈ [w], s ∈ [N]`) splits by free binary wiring. Define the vector-valued degree-`D`
multilinear polynomial `f : {0, 1}^m → {0, 1}^w`:

    f(y) = ⊕_{S ⊆ supp(y), |S| = D} x[S].

Notice `f(y) = 0^w` identically whenever `|y| < D`, and `f(y) = x[supp(y)]` whenever `|y| = D`. For `m = 2D + 1`:
1. **Upper half-space `{y ∈ {0, 1}^m : |y| ≥ D + 1}` (exact size `2^{m − 1} = 2^{2D}`):**
   Since `|y| + |¬y| = 2D + 1`, every complementary pair `{y, ¬y}` has exactly one member with weight `≥ D + 1` and
   one with weight `≤ D`. Thus the map `φ(y) = (y_0 XNOR y_{m−1}, …, y_{m−2} XNOR y_{m−1}) ∈ {0, 1}^{m − 1}`
   (which satisfies `φ(y) = φ(¬y)` and is 2-to-1 on `{0, 1}^m`) restricts to a **bijection** from
   `{y : |y| ≥ D + 1}` onto `[0, 2^{2D})`. Each server stores `T_half[φ(y)] = f(y)` (`2^{2D}` 4 KiB blocks).
2. **Middle layer `{y ∈ {0, 1}^m : |y| = D}` (exact size `N = C(m, D)`):**
   The colex rank `rank_colex(y) = Σ_{p=0}^{m−1} y_p · C(p, |y[0..p]|)` restricts to a **bijection** from
   `{y : |y| = D}` onto `[0, C(m, D))`. Each server stores `T_mid[rank_colex(y)] = f(y) = x[supp(y)]` verbatim
   (`C(m, D)` raw 4 KiB blocks, **zero preprocessing gates**!).

Pack the combined table `T = T_half ∥ T_mid` of `M = 2^{2D} + C(m, D)` 4 KiB blocks (`S_j = w · M`) with `m`-bit
block address `addr(y) = (hi(y), lo(y))`:
- If `|y| = D`: `hi(y) = 1`, `lo(y) = rank_colex(y)` (indexing `T_mid[rank_colex(y)] = f(y)`).
- If `|y| ≠ D`: `hi(y) = 0`, `lo(y) = φ(y)` (indexing `T_half[φ(y)]`, which equals `f(y)` when `|y| ≥ D + 1`, and
  a valid in-range dummy block when `|y| < D` that the client masks to `0`).

### 1.2 Protocol

- **Preprocess (`Preprocess_1, Preprocess_2`):** Both servers compute `T_half` via the truncated Möbius transform
  (`w · D · 2^{2D}` XOR gates) and store `T_mid = x` verbatim (`0` gates).
- **Query (`Query(i; z)`):** On `i = (c, s)` and uniform `z ∈ {0, 1}^m`, compute `v = 1_S ∈ {0, 1}^m` (where `S` is
  the `s`-th `D`-subset in colex order), send `q_1 = z` to server 1 (free wiring) and `q_2 = z ⊕ v` to server 2
  (`C_q,j = m`), and keep `(v, q_1, q_2, c)` as local state.
- **Answer (`Answer_j(q_j)`):** Server `j` computes all `V(m, r)` addresses `addr(q_j ⊕ 1_E)` (`|E| ≤ r`) via
  `build_answer_p1(D)` (`G_A,j = A_p1(D)` gates, `0` NOTs), reads those `V(m, r)` distinct 4 KiB blocks, and returns
  them directly (`R_j = B_j = V(m, r)`, `U_j = C_a,j = w · V(m, r)`).
- **Reconstruct (`Reconstruct`):** For each `E` (`|E| ≤ r`) and `j ∈ {1, 2}`, compute `π_E = ⋀_{p ∈ E} v_p` and
  `g_j[E] = [|q_j ⊕ 1_E| ≥ D]`, accumulate `out_blk = ⊕_{|E| ≤ r} π_E · (g_1[E]·a_1[E] ⊕ g_2[E]·a_2[E])`, and select
  bit `c` via the `3·(w − 1)`-gate MUX tree `M(w, 1)`.

## 2. Correctness (`ε_c = 0`) and pairwise-distinct reads (`B_j = R_j = V(m, r)`)

- **Pairwise-distinct addresses on every `q_j ∈ {0, 1}^m`:** Take distinct subsets `E, E' ⊆ [m]` with `|E|, |E'| ≤ r`,
  and let `y = q_j ⊕ 1_E`, `y' = q_j ⊕ 1_{E'}`. Then `y ⊕ y' = 1_{E Δ E'}` has `1 ≤ |E Δ E'| ≤ 2r = D − 1 < 2D + 1 = m`,
  so `y ≠ y'` and `y ≠ ¬y'`.
  - If `|y| = D` and `|y'| = D`: both have `hi = 1` and distinct colex ranks `rank_colex(y) ≠ rank_colex(y')`.
  - If exactly one has weight `D`: their MSB `hi` differs (`1 ≠ 0`).
  - If neither has weight `D`: both have `hi = 0` and `φ(y) ≠ φ(y')` (since `φ(y) = φ(y') ⇔ y ∈ {y', ¬y'}`).
  Hence all `V(m, r)` read addresses are statically distinct on every `q_j` (`B_j = R_j = V(m, r)`).
- **Exact finite-difference recovery:** For every `y = q_j ⊕ 1_E`: if `|y| ≥ D`, then `T[addr(y)] = f(y)` (from
  `T_half` if `|y| ≥ D + 1`, from `T_mid` if `|y| = D`) and `g_j[E] = 1`; if `|y| < D`, then `g_j[E] = 0 = f(y)`.
  Thus `g_j[E] · a_j[E] = f(q_j ⊕ 1_E)` identically! Therefore

      out_blk = ⊕_{E ⊆ S, |E| ≤ r} (f(z ⊕ 1_E) ⊕ f(z ⊕ 1_S ⊕ 1_E)).

  Since `D = 2r + 1` is odd, `E ↦ S \ E` pairs `{E ⊆ S : |E| ≤ r}` bijectively with `{E' ⊆ S : |E'| ≥ r + 1}`, so
  the sum ranges over ALL `2^D` subsets `E ⊆ S`: `out_blk = ⊕_{E ⊆ S} f(z ⊕ 1_E) = Δ_S f(z) = x[S]` identically
  (every monomial `∏_{p ∈ S'} y_p` with `S' ≠ S` and `|S'| = D` misses some `u ∈ S \ S'` and cancels in pairs
  `E, E ⊕ {u}`, while `S' = S` has `D`-th difference `1`). Selecting bit `c` returns `x[S][c] = x[i]`.

## 3. Privacy (`ε_p = 0`)

`q_1 = z` is uniform on `{0, 1}^m`, and `q_2 = z ⊕ 1_S` is also uniform on `{0, 1}^m` for every target `i`. Thus
`ε_p = 0` (`kp = p`).

## 4. Exact circuit constructions, gate counts, and §5 kind-3 irredundancy

All four circuits use only 2-input Boolean gates (`B_2`) with **zero standalone NOT gates**.

### 4.1 Preprocess: `G_P,j = w · D · 2^{2D}`

Each bit plane runs the `m`-stage truncated Möbius transform (`build_preprocess_1bit(D)` in `costs.py`) starting from
`A^{(0)}[y] = x[supp(y)]` for `|y| = D` and `A^{(0)}[y] = 0` otherwise. At stage `i = 0, …, m − 1`, for every `y`
with `y_i = 1` and `|y| ≥ D + 1`, `A^{(i+1)}[y] = A^{(i)}[y] ⊕ A^{(i)}[y ⊕ e_i]` (free wire copy if either operand
is structurally zero).
- **Exact gate count `Z_p1(D) = D · 2^{2D}`:** Before stage `i`, `A^{(i)}[v]` holds
  `⊕_{S ⊆ supp(v), |S| = D, S ∩ {i..m−1} = v ∩ {i..m−1}} x[S]`, which is non-zero iff `|v| ≥ D` and
  `|v ∩ {i..m−1}| ≤ D`. Thus for `y` with `y_i = 1` and `|y| ≥ D + 1`, `A^{(i)}[y ⊕ e_i]` is always non-zero
  (since `|y ⊕ e_i| ≥ D` and `|(y ⊕ e_i) ∩ {i..m−1}| = |y ∩ {i+1..m−1}|`), while `A^{(i)}[y]` is non-zero iff
  `|y ∩ {i..m−1}| ≤ D`, i.e., `|y ∩ {i+1..m−1}| ≤ D − 1`. For every `y` with `|y| ≥ D + 1`, **exactly the top `D`
  one-bits** of `y` satisfy `|y ∩ {i+1..m−1}| ≤ D − 1`! Since exactly half of `{0, 1}^{2D + 1}` has weight `≥ D + 1`
  (`2^{2D}` vertices), each receiving `D` XOR gates, the exact gate count per bit plane is **`D · 2^{2D}`**, and
  across `w` independent bit planes `G_P,j = w · D · 2^{2D}`.
- **Global §5 kind-3 irredundancy:** Every XOR gate `(i, y)` produces the exact non-empty linear support
  `Supp(i, y) = {S ⊆ supp(y) : |S| = D, S ∩ {i+1..m−1} = y ∩ {i+1..m−1}}` (combining two strictly disjoint non-empty
  supports `S ∋ i` and `S ∌ i`, so `|Supp(i, y)| ≥ 2`, never equal to any weight-1 input support). Moreover, `Supp(i, y)`
  uniquely determines BOTH `y` (as `⋃_{S ∈ Supp(i, y)} S`, since `|y ∩ {i+1..m−1}| ≤ D − 1` and `|y| ≥ D + 1` imply
  every element of `y ∩ {0..i}` belongs to some `S ∈ Supp(i, y)`) AND `i` (as the largest index `u ∈ y` outside
  `⋂_{S ∈ Supp(i, y)} S`, because every `u > i` in `y` is forced into every `S`, whereas `i` is omitted from at least
  one `S` since `|y \ {i}| ≥ D`). Thus every single input and gate wire computes a strictly distinct non-empty linear
  form over the independent database bits `x` (mechanically verified for `D = 3` and `D = 5` in `costs.small_case_test()`).

### 4.2 Answer: `G_A,j = A_p1(D)` (trie-shared, exact-carry address generator, `0` NOTs)

`build_answer_p1(D)` computes all `V(m, r)` `m`-bit read addresses `addr(q_j ⊕ 1_E)` (`|E| ≤ r`) in a single shared
signed-literal DAG (`_lgate` absorbs all internal negations into 2-input gate tables, `0` standalone NOTs):
1. **Shared half-space base (`m − 1` gates):** `base0[p] = q_p XNOR q_{m−1}` (`0 ≤ p ≤ m − 2`). For any `E`,
   `φ(q ⊕ 1_E)[p]` is the signed literal `(base0[p], 1[p ∈ E] ⊕ 1[m − 1 ∈ E])` (`0` extra gates).
2. **Canonical shared prefix weight DP `eq[p][A*][k]`:** For any flip-prefix `A = E ∩ {0..p−1}`, canonicalize
   `A* = A` if `0 ∉ A` else `A^c` (flipping `k ↦ p − k`, since `|¬y[0..p−1]| = p − |y[0..p−1]|`), memoized across all
   `E` in a single DAG (`p = 2, k = 1` uses 1-gate `q_0 ⊕ y_1`; `k = 0, p` use 1-gate AND; otherwise `t_1 ∨ t_0`).
   This directly yields `hi(E) = eq[m][E][D] = [|q ⊕ 1_E| = D]`.
3. **Trie-shared exact-carry colex rank accumulator `S[p][A]`:** For `y = q ⊕ 1_E`,
   `rank_colex(y) = Σ_{j=0}^{m−1} y_j · C(j, |y[0..j]|)`.
   - *Base `p = 3` (`2` gates per `A` on `{0, 1, 2}`):* Since `C(0, 1) = 0`, `C(1, 1) = 1`, `C(2, 1) = 2`, `C(2, 2) = 1`,
     exact truth-table inspection on `(y_0, y_1, y_2)` gives `S_3[0] = (y_0 ⊕ y_1) ∧ (y_1 ⊕ y_2)` and `S_3[1] = ¬y_0 ∧ y_2`
     (exact on all 8 inputs, matching `rank_colex` for every weight).
   - *Exact Pascal-identity step `p = 4, …, m`:* Because `rk = S[m][E]` is ONLY observed through `MUX(hi(E), rk, φ)`
     when `|y| = D`, every observable input satisfies `|y[0..p−1]| ∈ [max(0, D − (m − p)), min(p, D)]`, so step `p`
     (processing bit `j = p − 1`) only includes `k ∈ [max(1, D − (m − p)), min(p − 1, D)]`. The indicators
     `ind_k = y_{p−1} ∧ eq[p − 1][A_prev][k − 1]` are mutually exclusive across `k`, so the added term `term_p` has bit
     `b` equal to `⋁_{k : (C(p−1, k) ≫ b) & 1} ind_k`.
     By **Pascal's identity**, for every prefix length `p − 1` and every valid weight `w`, the colex ranks of all
     `w`-subsets of `{0, …, p − 2}` cover the **exact contiguous interval `[0, C(p − 1, w) − 1]`**. Hence across all
     weight-`D`-reachable inputs, `(S_{p−1}, term_p)` ranges over the exact union of `{(a, 0) : 0 ≤ a < C(p−1, w)}` and
     `{(a, C(p−1, k)) : 0 ≤ a < C(p−1, k − 1)}` (`k_lo ≤ k ≤ k_hi`). For each bit `i`, `analyze_adder_step(p, D)`
     computes in `O(D)` time the exact set `combos[i] ⊆ {0, 1}^3` of achievable `(a_i, b_i, c_{in,i})` triples (using
     `c_{in,i} = 1 ⇔ (a mod 2^i) + (b mod 2^i) ≥ 2^i`), drops structurally zero inputs, and selects the exact minimal
     carry-out formula matching `maj(a_i, b_i, c_{in,i})` on **every** triple in `combos[i]` (`add_no_c`, `add_no_b`,
     `add_no_cout`, `add_cout_c`, `add_cout_ab_or_c`, `add_cout_axb_c`, `add_cout_a_boc`, `add_cout_b_aoc`,
     `add_full_adder`). Every single branch that fires in `PARAMS = [5, 7, 9]` already fires at `D = 5` (100% branch
     coverage).
4. **Final address MUX (`m − 1` bits per `E`):** For `p ≥ ⌈log₂ C(m, D)⌉` (or `rk[p] = 0`), `lo[p] = ¬hi ∧ φ_p`
   (1 gate); otherwise `lo[p] = φ_p ⊕ (hi ∧ (rk[p] ⊕ φ_p))` (3 gates), with `allow_neg_out = False` (`0` NOTs).

`costs.small_case_test()` exhaustively verifies functional correctness, pairwise-distinct addresses, zero NOTs, and
**zero restricted ODCs (`const = 0, own = 0, not = 0`)** across ALL `128` inputs at `D = 3` (`531` gates) AND ALL
`2,048` inputs across ALL `67` reads at `D = 5` (`10,082` gates), plus sampled checks on `D = 7` (`119,732` gates)
and `D = 9` (`1,621,034` gates).

### 4.3 Query: `G_Q = Q_p1(D) = U(m, D) + m`

`build_query(D)` unranks the target `D`-subset `S ⊆ [2D + 1]` directly via the uniform structural colex unranking
circuit `build_unrank(c, s_w, 2D + 1, D)` (`U(m, D)` gates) and computes `q_2 = z ⊕ 1_S` (`m` XOR/XNOR gates,
absorbing any trailing NOT on `v_p` with `0` standalone NOTs).

**Whole-range proof of simulation invariants (I1)–(I3) for `build_unrank(m, D)` (`m = 2D + 1`, odd `D ≥ 5`):**
For any valid rank `s_0 ∈ [0, C(m, D))`, let `S` be the `s_0`-th `D`-subset in colex order, and at the start of step
`p ∈ {m − 1, …, 0}` let `t* = |S ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Downward
induction on `p = m − 1, …, 0` preserves:
- **(I1)** `τ_t = [t* = t]` identically for every `t ∈ T` and every `p ∈ {m − 1, …, 0}` across all `m, D`
  (no Rule-5b state-flag relaxation is present anywhere in `build_unrank`).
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
    `h > j` (`r*_h = 1, c_h = 0, k_h = 1`); (ii) `r*_hi = c_hi` forces `r*_j = 0` (else `r* ≥ hi_j ≥ cap > r*`), so
    `c_j ∨ r*_j = c_j`; (iii) `r*_hi < c_hi` forces carry `0` at `h > j` (`r*_h = 0, c_h = 1, k_h = 0`).
- **Soundness of Rule 5 (guard omission):** For `t ≠ t*` with `can_omit = True`, `x = s_bus mod 2^{w_t} ∈ I_{t*} mod 2^{w_t}`:
  under clause (a), omitting OR gates on `M_skip` computes `[x & ¬M_skip ≥ C(p, t)]`, which is `0` since
  `_max_masked_on_interval` upper-bounds `x & ¬M_skip < C(p, t)` (or `max(x) < 2^{w_t − 1}` under `only_msb_ge`);
  under clause (b) (`t = 1, t* ≥ 1`), `c_{w_1} = 1 ⇒ ι_{t*} = 1`, `t = 1` never modifies `s`, and `stay_1 = 0`.
  Hence `v_p = [p ∈ S]` and `τ'_t = [t*' = t]` (preserving (I1)).
- **Exactness of Rules 1, 2, 4b, `only_msb_ge`, at-most-one-active-shift, and interval updates (preserving (I2)–(I3)):**
  First, at any `(p, t)` with `rem_cap = C(p, t − 1) = cap − c > 1` (`rem_w = ⌈log₂ rem_cap⌉`, so `2^{rem_w − 1} < rem_cap`),
  **at most one bit `j` can ever satisfy `_check_multistep_r4b(p, t, j, c, cap)` — namely `j = rem_w − 1`**:
  `low = c mod 2^j > 0` and `s_min + 2^j ≥ cap` (`s_min = c − low + 2^j < c + 2^j`) give
  `c + 2^{j+1} > s_min + 2^j ≥ cap = c + rem_cap > c + 2^{rem_w − 1}`, so `j ≥ rem_w − 1`, while the loop tests
  `j < min(w_t, rem_w) ≤ rem_w`.

  Now assume `t* ≥ 2` and `p ∈ S` (`ι_{t*} = 1`, `r* ≥ c = C(p, t*)`), so `y = r* − c < C(p, t* − 1) ≤ 2^{r_{t*}}`
  (only bits `j < min(b_{p−1}, w_{t*}, r_{t*})` are read at steps `≤ p − 1`). By (I2), either `s_lo = r*` or
  `s_lo = r* + 2^{j_1}` (`j_1 ∈ P_{t*}, j_1 < w_{t*}, 0 < c ≤ r* < 2^{j_1}`):
  - **Case 1 (unshifted `s_lo = r*`, or dropped old shift `s_lo = r* + 2^{j_1}` with `j_1 ≥ r_{t*}`):**
    For every updated bit `j < min(b_{p−1}, w_{t*}, r_{t*})`, `j < r_{t*} ≤ j_1`, so `s_j = r*_j` and `c_j(s_lo) = c_j(r*)`
    match unshifted subtraction `y = r* − c` identically, and any old shift `j_1 ≥ r_{t*}` vanishes modulo `2^{r_{t*}}`
    at `p − 1` (`w_{t* − 1} ≤ r_{t*} ≤ j_1`). Non-folded bits yield `ns[j] = y_j`. At the unique possible folded bit
    `j = r_{t*} − 1` (eligible under `j_1 ≥ r_{t*}` since `j < j_1`): if `c_j(r*) = 1`, `ns[j] = y_j`; if `c_j(r*) = 0`,
    `r* ∈ [s_min, min(cap − 1, s_min + low − 1)]`, so `y = r* − c ∈ [lo, hi]` with `hi < 2^j` (`y_j = 0`), replacing
    `c_j = 0` by `1` gives `s'_lo = y + 2^j` (single active shift `j ∈ P'_{t* − 1}`), and `_check_multistep_r4b` verifies
    the forced-take chain `C(p − u, t* − u) ≤ lo_u ≤ y_u ≤ hi_u < 2^j` until `t* − u = 1` or bit `j` is dropped.
    When `r4b_msb_only[t* − 1]` is set (`j = r_{t*} − 1`, `P_{t*} = ∅`, no stay into `t* − 1`, `c' = s_min − c = 2^j − low`):
    (i) `c_j = 0` gives `s'_lo = y + 2^j`, `y ≥ c'`, `s'_j = 1 = [y ≥ c']`;
    (ii) `c_j = 1, r* ≫ j = c ≫ j` gives `y = (r* mod 2^j) − low < c' < 2^j`, `s'_j = 0 = [y ≥ c']`;
    (iii) `c_j = 1, r* ≫ j = (c ≫ j) + 1` gives `y = 2^j + (r* mod 2^j) − low ≥ 2^j > c'`, `s'_j = 1 = [y ≥ c']`.
  - **Case 2 (retained old shift `s_lo = r* + 2^{j_1}` with `j_1 < r_{t*}`):**
    Here `0 < c ≤ r* < 2^{j_1}`, so `y < 2^{j_1}` (`y_u = 0` for `u ≥ j_1`), `r*_u = c_u = 0` and `k_u = 1` for all
    `u ≥ j_1`, and `c_u(s_lo) = 1` for all `u ≥ j_1` (no borrow out of bit `j_1 − 1`, then OR carry with `k_u = 1`).
    Bits `j < j_1` are never folded (`r_{t*} − 1 ≥ j_1 > j`), giving `ns[j] = y_j = (y + 2^{j_1})_j`; bit `j = j_1`
    has `s_{j_1} = k_{j_1} = c_{j_1}(s_lo) = 1, y_{j_1} = 0`, so both normal update and Rule-4b fold (`k_{j_1} = 1`,
    no-op) leave `ns[j_1] = 1 = (y + 2^{j_1})_{j_1}`; bits `j > j_1` have Rule 4b blocked (`rule4b_pend_skip`), and
    normal update with `s_j = 0, k_j = c_j(s_lo) = 1` leaves `ns[j] = 0 = (y + 2^{j_1})_j`. Thus
    `s'_bus mod 2^{r_{t*}} = y + 2^{j_1}` (exact same single active shift `j_1 ∈ P'_{t* − 1}`).
  - **Sound interval propagation (`new_bus_iv`, preserving (I3)):** Stay (`r* < c`) only occurs on unshifted executions
    `s_lo = r*`, retained by `[lo, min(hi, c − 1)]`. On take (`t + 1 → t`), `hi_cap = 2^{w_{ab}} − 1` when `P_{t+1} ≠ ∅`,
    so `s_lo ∈ [c_{ab}, hi_cap]`. On bits `< r_{ab}` (`sr = 2^{r_{ab}}`), if `(rhi − rlo) ≥ sr` or `ylo > yhi`,
    `_shift_blk` returns the full block `[(off_r, off_r + sr − 1)]`; otherwise: if unshifted or dropped (`j_1 ≥ r_{ab}`,
    `2^{j_1} ≡ 0 mod sr`), `(s_lo − c_{ab}) mod sr = y`, covering both `y` and `y + 2^{sj}` (`sj ∈ shifts_in`); if
    retained (`j_1 < r_{ab}`), by Case 2 `s'_lo = (r* − c_{ab}) + 2^{j_1} = (s_lo − c_{ab}) mod sr` (as `0 ≤ r* − c_{ab} < 2^{j_1}`
    and `2^{j_1 + 1} ≤ sr`), already in `[ylo, yhi]`. Sound hulls preserve `s'_bus ∈ new_bus_iv[t*']`. ∎

`costs.small_case_test()` exhaustively verifies BOTH exact colex-membership outputs (`outs == want_mem`) AND
exact invariants `(I1)–(I3)` across all 11 `UNRANK_SMALL_CASES` covering 100% of branches fired in `PARAMS = [5, 7, 9]`,
and exhaustively evaluates the complete `build_query(5)` circuit on ALL `C(11, 5) · 2^{11} = 946,176` `(s, z)` inputs
(as well as `build_query(3)` on all `4,480` `(s, z)` inputs and full end-to-end `Prep → Query → Answer → Reconstruct`
correctness across all `4,480 × 2 = 8,960` `(s, z, c)` executions at `D = 3, w = 2`). Moreover, `checkers/odc_scan.py`
confirms **zero** removable gates on `build_query(5)` (`311` gates), `build_query(7)` (`734` gates), and `build_query(9)`
(`1,589` gates).

### 4.4 Reconstruct: `G_R = Σ_{s=2..r} C(m, s) + 2·Pyr_p1(D) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1)`

`build_reconstruct` consists of five zero-NOT stages (identical in structure to accepted `e6afb18a`, generalized from
`m = 2D − 1` to `m = 2D + 1`):
1. **Predicates `π_E = ⋀_{p ∈ E} v_p` (`2 ≤ |E| ≤ r`):** `Σ_{s=2..r} C(m, s)` gates via `_lAND` (absorbing any
   polarity of `v_lits[p]`; `|E| = 1` stays as signed literal `v_lits[p]`).
2. **Two threshold pyramids `build_threshold_pyramid_p1(q_j, D)` (`2 · Pyr_p1(D)` gates):**
   - *Pruned 1-bit DP (`14·r^2 + 16·r + 2` gates):* computes `dp[i][k] = [|q_j[0..i−1]| ≥ k]` for `i = 1..m`
     (`m = 4r + 3`) and `k ∈ [max(1, r + 1 − (m − i)), min(i, 3r + 1)]`. Counting `(i, k)` pairs:
     - `i = 1`: `k = 1` (`0` gates, input `q_0`).
     - `2 ≤ i ≤ 3r + 1`: `k = 1` (`1` gate, OR), `k = i` (`1` gate, AND), and `i − 2` interior `k`'s (`2` gates each) →
       `2i − 2` gates, summing to `2 · Σ_{i=2}^{3r+1} (i − 1) = (3r)(3r + 1) = 9r^2 + 3r` gates.
     - `i = 3r + 2`: `k ∈ [1, 3r + 1]` (`k = 1`: `1` gate; `k = 2..3r + 1`: `2` gates each) → `6r + 1` gates.
     - `i = 3r + 3`: `k ∈ [1, 3r + 1]` → `6r + 1` gates.
     - `i = 3r + 3 + u` (`u = 1..r`): `k ∈ [u + 1, 3r + 1]` (`3r + 1 − u` interior values, `2` gates each) →
       `2 · Σ_{u=1..r} (3r + 1 − u) = 2(r(3r + 1) − r(r + 1)/2) = 5r^2 + r` gates.
     - Total DP gates: `(9r^2 + 3r) + (6r + 1) + (6r + 1) + (5r^2 + r) = 14·r^2 + 16·r + 2`!
   - *Monotone 2-gate pyramid:* for `s = 1..r` and each `E = E' ∪ {p}` (`p = max(E)`), computes
     `F(E, t) = F(E', t + 1) ∨ (¬q_{j, p} ∧ F(E', t − 1))` for `t ∈ [D − rad, D + rad]` (`rad = min(r − s, m − 1 − p)`),
     totaling `2 · Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1) · (2·min(r − s, m − 1 − p) + 1)` gates.
3. **Mask predicates `m_{j, E} = π_E ∧ g_j[E]` (`E ≠ ∅`):** `2 · (V(m, r) − 1)` gates.
4. **Block-level masked XOR accumulation (`w · (4·V(m, r) − 1)` gates):** for each bit `b ∈ [w]`,
   `(g_1[∅] ∧ a_1[∅, b]) ⊕ (g_2[∅] ∧ a_2[∅, b])` (`3` gates) plus `V(m, r) − 1` terms `(m_{1,E} ∧ a_1[E, b]) ⊕ (m_{2,E} ∧ a_2[E, b])`
   XORed into the accumulator (`4` gates each), totaling `3 + 4(V(m, r) − 1) = 4·V(m, r) − 1` gates per bit.
5. **Bit-selection MUX tree `M(w, 1)`:** `3·(w − 1)` gates (`reference_circuits.py`).

**§5 kind-3 irredundancy of `Reconstruct` after composition with `Prep` and `Answer` (all odd `D ≥ 3`, `w = 2^t ≥ 2`):**
To establish output-level observability and non-descendant separation on the *actual* honest composed distribution
`(S, z, x, c) ↦ (v = 1_S, q_1 = z, q_2 = z ⊕ 1_S, a_1 = Answer_1(q_1, DS_1(x)), a_2 = Answer_2(q_2, DS_2(x)), c)`, we
use two exact algebraic lemmas on the degree-`D` homogeneous multilinear polynomial `f_x(y) = Σ_{|U|=D} x_U · ∏_{u∈U} y_u`:

1. **Universal Single-Monomial Lifting Lemma.** For *every* `q_j ∈ {0, 1}^m`, *every* `E` (`|E| ≤ r`), and *every*
   bitplane `b ∈ [w]`, let `y_0 = q_j ⊕ 1_E` and define the effective evaluation vertex `y_eff = y_0` if `|y_0| ≥ D`
   and `y_eff = y_0 ⊕ 1^m` if `|y_0| < D` (the exact vertex stored at `addr(y_0)` in `DS_j`). Because `m = 2D + 1`,
   `|y_0| < D ⇒ |y_0 ⊕ 1^m| = 2D + 1 − |y_0| ≥ D + 2 > D`, so **`|y_eff| ≥ D` unconditionally**. Choosing any `D`-subset
   `U ⊆ y_eff` and setting the 1-monomial database `x = e_{U, b}` (only `x[U, b] = 1`, all other entries `0`) yields
   `a_j[E, b] = f_{e_{U, b}}(y_eff) = 1[U ⊆ y_eff] = 1`, whereas `x = 0` yields `a_j[E, b] = 0`.
2. **Exact Term-Isolation Lemma.** Fix any `E_0` (`|E_0| ≤ r`), any server `j ∈ {1, 2}`, any bitplane `b ∈ [w]`, and
   any `D`-subset `S ⊇ E_0`. Set the honest query pair `(q_j, q_{3−j}) = (1_S ⊕ 1_{E_0}, 1_{E_0})` (realized by
   `z = q_1` since `q_1 ⊕ q_2 = 1_S`) and `c = b`:
   - On server `3 − j`, every `|E'| ≤ r` satisfies `|q_{3−j} ⊕ 1_{E'}| ≤ |E_0| + |E'| ≤ 2r = D − 1 < D`, so
     `g_{3−j}[E'] = 0` and `m_{3−j, E'} = 0` for *every* `E'`.
   - On server `j`, every `E' ⊆ S` (`π_{E'} = 1`) satisfies `q_j ⊕ 1_{E'} = 1_{S \ (E_0 Δ E')}`: for `E' = E_0` this is
     `1_S` of weight `D` (`g_j[E_0] = 1, m_{j, E_0} = 1`), whereas for every `E' ⊆ S` with `E' ≠ E_0`, `E_0 Δ E' ⊆ S` is
     non-empty so `|q_j ⊕ 1_{E'}| < D` (`g_j[E'] = 0, m_{j, E'} = 0`).
   - Thus **`m_{j, E_0} = 1` is the unique active mask** in the entire circuit, and toggling `x` between `0` and `e_{S, b}`
     toggles `a_j[E_0, b]` between `0` and `1` (and toggles the final reconstruction bit `out` between `0` and `1`), while
     keeping every other mask `m_{j', E'} = 0` (`(j', E') ≠ (j, E_0)`).

Applying these two lemmas to every gate of `Reconstruct`:
- *Masking ANDs `p_{j, E, b} = m_{j, E} ∧ a_j[E, b]`, term XORs, accumulator XORs, and `M(w, 1)` MUX gates:* By Lemma 2
  at `(E_0, j, b)` with `c = b`, flipping any `p_{j, E_0, b}`, its enclosing term XOR, any downstream accumulator XOR, or
  any MUX gate along the path from bitplane `b` directly flips `out`, proving non-zero observability; toggling `x`
  between `0` and `e_{S, b}` toggles `p_{j, E_0, b}`, its term XOR, and its accumulator XOR on `b` while holding all
  index/query/pyramid/mask wires and all other bitplanes `b' ≠ b` fixed at `0`, separating them from `{0, 1}`, all
  control wires, and all other bitplanes. Within bitplane `b`, `p_{j, E_0, b} = 1` uniquely at `(S, q_j = 1_S ⊕ 1_{E_0},
  x = e_{S, b})` separates every `p_{j, E_0, b}` and every partial accumulator from every other `p_{j', E', b}` and
  partial accumulator (and from `a_j[E_0, b]` by keeping `x = e_{U, b}` with `U ⊆ q_j ⊕ 1_{E_0}` while dropping an element
  of `E_0` from `S` so `m_{j, E_0} = 0, a_j[E_0, b] = 1` when `E_0 ≠ ∅`, or toggling `|q_j| = D − 1` with `U ⊆ ~q_j` so
  `g_j[∅] = 0, a_j[∅, b] = 1`).
- *Mask predicates `m_{j, E} = π_E ∧ g_j[E]` (`E ≠ ∅`) and `π_E` (`2 ≤ |E| ≤ r`):* By Lemma 2 at `(E_0 = E, j, b)` with
  `x = e_{S, b}`, `a_j[E, b] = 1` and `m_{j, E} = 1` uniquely, so flipping `m_{j, E}` or `π_E` flips `out`; choosing
  `S' ⊉ E` (`π_E = 0`) with `q_j` having `|q_j ⊕ 1_E| = D` and `U = q_j ⊕ 1_E` gives `(π_E, g_j[E], a_j[E, b]) = (0, 1, 1)`,
  while `S ⊇ E` with `|q_j ⊕ 1_E| = D − 1` and `U ⊆ ~(q_j ⊕ 1_E)` (Lemma 1) gives `(π_E, g_j[E], a_j[E, b]) = (1, 0, 1)`,
  observing `m_{j, E}` and separating `m_{j, E}`, `π_E`, and `g_j[E]` from `{0, 1}` and all non-descendant wires.
- *Threshold pyramids `Pyr_1, Pyr_2`:* Each `q_j` is marginally uniform on `{0, 1}^m`. We prove an **Unconditional
  Composed-Pyramid Isolation Lemma** valid for *every* odd `D ≥ 3`, *every* `q_j ∈ {0, 1}^m`, *every* `D`-subset
  `S ⊆ [m]`, and *every* non-empty subset `A ⊆ {E' ⊆ S : |E'| ≤ r}`:
  - Let `M_A = {y_eff(q_j ⊕ 1_{E'}) : E' ∈ A}` (pairwise distinct vertices of weight `≥ D` since `|E' Δ E''| ≤ 2r = D − 1 < m`),
    partitioned into `P_A` (vertices with `y_eff = y`, matching `q_j` on `S^c`) and `N_A` (vertices with `y_eff = ~y`,
    matching `~q_j` on `S^c`). Pick any non-empty group `G ∈ {P_A, N_A}` and pick `v^* ∈ G` maximizing
    `s^* := |v^* ∩ S|` over `G`. Since `|v^*| ≥ D` and `s^* ≤ |S| = D`, we have `0 ≤ D − s^* ≤ |v^* ∩ S^c|`.
    Choose any `(D − s^*)`-subset `R ⊆ v^* ∩ S^c` and set `U := (v^* ∩ S) ∪ R` (`|U| = D`) and `x := e_{U, b}`:
    1. For every `v ∈ G`: `v` agrees identically with `v^*` on `S^c` and `|v ∩ S| ≤ s^*`, so
       `U ⊆ v ⇔ v^* ∩ S ⊆ v ∩ S ⇔ v ∩ S = v^* ∩ S ⇔ v = v^*`.
    2. For every `v ∈ M_A \ G`: if `s^* < D`, then `R` is non-empty and lies in `v^* ∩ S^c`, which is disjoint from
       `v ∩ S^c`, so `U ⊈ v`; if `s^* = D`, then `U = S`, and `S ⊆ v` would mean one of `E^*, E'` equals `(~q_j) ∩ S`
       and the other equals `q_j ∩ S`, forcing `|E^*| + |E'| = |S| = D`, contradicting `|E^*| + |E'| ≤ 2r = D − 1`!
    Hence `f_{e_{U, b}}(v^*) = 1` and `f_{e_{U, b}}(v) = 0` for every other `v ∈ M_A \ {v^*}`, so
    `⊕_{E' ∈ A} a_j[E', b] = 1`!
  - Therefore, for *any* standalone witness `(q_j, E_0)` where flipping an internal DP or pyramid gate `g` of `Pyr_j`
    flips `g_j[E_0]` (and possibly a subset `A ⊆ {E' ⊆ S : |E'| ≤ r}` containing `E_0`), picking any `D`-subset
    `S ⊇ E_0`, setting `q_{3−j} = q_j ⊕ 1_S`, `c = b`, and `x = e_{U, b}` from the lemma flips `out` by exactly
    `⊕_{E' ∈ A} a_j[E', b] = 1` (while `x = 0` flips `out` by `0`, and varying `b` separates `Pyr_j` from all
    bitplane wires; peeling off `v^*` inductively also shows the `V(D, r)` coordinates `(a_j[E', b])_{E' ⊆ S, |E'| ≤ r}`
    are linearly independent over `F_2` for every `(q_j, S)`!). Moreover, `costs.small_case_test()` mechanically
  verifies **zero dead, zero constant, zero own-input, and zero global non-descendant wire replacements** on the full
  composed `build_reconstruct(D = 3, w = 2)` circuit (`171` gates) over actual honest `(Prep, Query, Answer)` executions
  (`verify_reconstruct_composed_odc_D3`), in addition to zero global replacements on `Pyr_p1(3)` (`46` gates) and zero
  restricted ODCs on `Pyr_p1(5)` (`262` gates).

## 5. Exact evaluation of headline direct sum at `n = 10^{10}` (`rules.md` §5.3)

Take `X = m19D9` (`D = 9, m = 19, r = 4`, `C(19, 9) = 92,378`, `n_X = 32,768 · 92,378 = 3,027,042,304`,
`M_X = 2^{18} + 92,378 = 262,144 + 92,378 = 354,522`, `S_X,j = 32,768 · 354,522 = 11,616,976,896`,
`V(19, 4) = 5,036`, `R_X,j = B_X,j = 5,036`, `U_X,j = C_a,X,j = 165,019,648`, `G_A,X,j = A_p1(9) = 1,621,034`,
`Z_p1(9) = 9 · 2^{18} = 2,359,296`, `G_P,X,j = 32,768 · 2,359,296 = 77,309,411,328`, `C_q,X,j = 19`,
`G_Q,X = Q_p1(9) = 1,589`, `Pyr_p1(9) = 14,984`, `G_R,X = 660,189,179`, `kc = p, kp = p`) with `a = 3`, and
`Y = m15D7` (`D = 7, m = 15, r = 3`, `C(15, 7) = 6,435`, `n_Y = 32,768 · 6,435 = 210,862,080`,
`M_Y = 2^{14} + 6,435 = 16,384 + 6,435 = 22,819`, `S_Y,j = 32,768 · 22,819 = 747,732,992`,
`V(15, 3) = 576`, `R_Y,j = B_Y,j = 576`, `U_Y,j = C_a,Y,j = 18,874,368`, `G_A,Y,j = A_p1(7) = 119,732`,
`Z_p1(7) = 7 · 2^{14} = 114,688`, `G_P,Y,j = 32,768 · 114,688 = 3,758,096,384`, `C_q,Y,j = 15`,
`G_Q,Y = Q_p1(7) = 734`, `Pyr_p1(7) = 1,798`, `G_R,Y = 75,568,311`, `kc = p, kp = p`) with `b = 5`:
- Coverage: `3 · 3,027,042,304 + 5 · 210,862,080 = 9,081,126,912 + 1,054,310,400 = 10,135,437,312 ≥ 10^{10}`.
- Alignment: both `S_X,j` and `S_Y,j` are exact multiples of `w = 32,768` (`0` alignment gap).
- Per-server totals (`j ∈ {1, 2}`, identical):
  - `S = 3 · 11,616,976,896 + 5 · 747,732,992 = 34,850,930,688 + 3,738,664,960 = 38,589,595,648` (`3.8590n ≤ 4.0n`),
  - `R = 3 · 5,036 + 5 · 576 = 15,108 + 2,880 = 17,988`,
  - `G_A = 3 · 1,621,034 + 5 · 119,732 = 4,863,102 + 598,660 = 5,461,762`,
  - `W = 32,768 · 17,988 + 5,461,762 = 589,430,784 + 5,461,762 = 594,892,546`,
  - `C_q = 19 + 15 = 34`, `C_a = 3 · 165,019,648 + 5 · 18,874,368 = 495,058,944 + 94,371,840 = 589,430,784`,
    `C = 589,430,784 + 34 = 589,430,818`,
  - `G_P = 3 · 77,309,411,328 + 5 · 3,758,096,384 = 231,928,233,984 + 18,790,481,920 = 250,718,715,904`,
  - `P = S + G_P = 38,589,595,648 + 250,718,715,904 = 289,308,311,552`.
- Client gates (`rules.md` §5.3 via `reference_circuits.py`):
  - `D(10^{10}, 3,027,042,304) = 139`, `E(10^{10}, 9,081,126,912) = 35`, `D(10^{10}, 210,862,080) = 263`,
  - `Sel(X, 3) = 3 · 660,189,179 + 3 · 2 = 1,980,567,543`,
  - `Sel(Y, 5) = 5 · 75,568,311 + 3 · 4 = 377,841,567`,
  - `L = 1,589 + 734 + 139 + 35 + 263 + 1,980,567,543 + 377,841,567 + 3 = 2,358,411,873`.
- Error bounds: `ε_c = max(0, 0) = 0`, `ε_p = 0 + 0 = 0` (`perfect`).

## 6. Native points & nominations

`costs.py` declares `m11D5` (`D = 5`), `m15D7` (`D = 7`), and `m19D9` (`D = 9`), and nominates the direct sum
`3 × m19D9 + 5 × m15D7` at `n = 10^{10}`.

## 7. Relation to published work

- **Source.** Extends Henzinger–Ragavan odd-degree finite-difference PIR and our accepted `fd-halfspace-4KiB` (`e6afb18a`,
  `m = 2D − 1`, `S/n = 2^{m−1}/C(m, D)`).
- **What is new here.** Moving from `m = 2D − 1` (`S = 2^{2D − 2}` blocks) to `m = 2D + 1` (`S = 2^{2D} + C(2D + 1, D)`
  blocks, storing the upper half-space `|y| ≥ D + 1` via `φ(y)` and the middle layer `|y| = D` verbatim via `rank_colex(y)`),
  combined with our exact-carry trie-shared `Answer_j` circuit (`A_p1(9) = 1,621,034`, `0` NOTs, `0` restricted ODCs on
  `D = 3, 5`) and closed-form truncated Möbius preprocessing `Z_p1(D) = D · 2^{2D}`, increases the database capacity per
  read by **1.54×** inside `S ≤ 4.0n`! At `n = 10^{10}`, `3 × m19D9 + 5 × m15D7` achieves **`W = 594,892,546`** at
  `S = 3.8590n ≤ 4.0n` — cutting server work **`W` by `34.92%`**, communication **`C` by `35.52%`**, and client work
  **`L` by `35.50%`** compared to our previous `#1 W | S ≤ 4.0n` record (`fd-halfspace-4KiB`, `e6afb18a`, `W = 914,096,168`),
  with perfect correctness (`ε_c = 0`) and perfect privacy (`ε_p = 0`).
