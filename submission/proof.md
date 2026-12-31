# Cyclic-Orbit Complete `K_B^{(3)}` Woodruff–Yekhanin Two-Server PIR (`wy-kb3-cyclic`)

## 0. Theorem and exact cost formulas

**Theorem.** For every odd integer `p ≥ 5` and integer `t ≥ 1` (putting `B = 2^p`, `L_blk = 2^t`, `H = C(B, 3)`,
`m = B · L_blk`, `n_0 = H · L_blk^3`, and block size `w = 32,768`), there is a two-server information-theoretic PIR
scheme (`wy-kb3-cyclic`) for databases of `n_0` bits over the complete 3-uniform hypergraph `K_B^{(3)}` with:
- **Perfect correctness** (`ε_c = 0`, `kc = p`) and **perfect one-server privacy** (`ε_p = 0`, `kp = p`),
- **Identical per-server quantities** (`j ∈ {1, 2}`):
  - `S_j = n_0`, `R_j = B_j = ⌈n_0 / w⌉`, `U_j = n_0`,
  - `G_A,j = 4 · n_0 + 4 · C(B − 1, 2) · L_blk^2 − m`,
  - `G_P,j = 0`, `C_q,j = m`, `C_a,j = m`,
- **Client gate counts:**
  - `G_Q = U_cyclic(p) + 2·B + (4·B + 2)·t + B · GDec(t) + m`, where `U_cyclic(p)` is the exact procedure-defined gate
    count of the zero-NOT, closed-form cyclic 3-subset unranker `build_cyclic_unrank3_into(p)` in `costs.py`
    (`U_cyclic(5) = 253`, `U_cyclic(7) = 673`), `Dec_pow2(1) = 0`,
    `Dec_pow2(k) = Dec_pow2(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k` (`k ≥ 2`), and `GDec(1) = 2`,
    `GDec(k) = GDec(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k` (`k ≥ 2`),
  - `G_R = 3·m − 1`.

**Headline point at `n = 10^{10}` bits (`p5_t7`, `p = 5 [B = 32], t = 7 [L_blk = 128], H = 4,960, m = 4,096`, `pad`):**
`n_0 = 10,401,873,920 ≥ 10^{10}`, yielding:
- **`W = 52,039,839,744`** (`R = B_blk = 317,440`, `G_A = 41,637,965,824`),
- **`S = 10,401,873,920`** (`1.0402n`),
- **`C = 8,192`** (`C_q = C_a = 4,096`),
- **`L = 22,922`** (`G_Q = 10,635`, `G_R = 12,287`),
- **`P = 10,401,873,920`** (`G_P = 0`),
- **`C · L = 187,777,024`**.

## 1. Construction

### 1.1 Cyclic-orbit `K_B^{(3)}` bijection (`B = 2^p`, odd `p ≥ 5`)

Because `B = 2^p` with odd `p ≥ 5` satisfies `2^p ≡ 2 (mod 3)`, we have `gcd(B, 3) = 1`. Consider the cyclic
translation action `(a, {u, v, w}) ↦ {u + a, v + a, w + a} (mod B)` of `Z_B` on all `H = C(B, 3)` 3-subsets of `Z_B`:
- **Free action:** No 3-subset `{u, v, w} ⊂ Z_B` is fixed by any non-zero translation `a ∈ Z_B \ {0}` (fixing a 3-subset
  requires `3a ≡ 0 (mod B)`, impossible since `gcd(B, 3) = 1`). Thus `Z_B` partitions all `C(B, 3)` 3-subsets into
  exactly `M(B) = C(B, 3) / B = (B − 1)(B − 2) / 6` orbits of size `B`.
- **Canonical gap characterization:** Every 3-subset `{u, v, w} ⊂ Z_B` induces three cyclic gaps `(d_1, d_2, d_3)`
  with `d_1, d_2, d_3 ≥ 1` and `d_1 + d_2 + d_3 = B`. Since `gcd(B, 3) = 1`, `d_1 = d_2 = d_3` is impossible, so among
  its three cyclic rotations there is a **unique** rotation satisfying:

      1 ≤ d_1 < d_3   AND   1 ≤ d_2 ≤ d_3   (equivalently, 2·d_1 + d_2 ≤ B − 1 and d_1 + 2·d_2 ≤ B).

  Indeed, if a single gap is the strict maximum, it must sit in `d_3`; if two gaps tie for maximum (`m < M = M`), the
  strictly smaller gap `m` must sit in `d_1`, giving `(m, M, M)`.
- **Exact closed-form bijection from `[0, M(B))` to all `M(B)` canonical gap pairs `(d_1, d_2)`:**
  Put `h = B / 2 = 2^{p − 1} ≡ 1 (mod 3)`, `q = (B − 2) / 3` (an exact even integer), and `K_max = q / 2 = (h − 1) / 3`.
  Note the exact algebraic identity:

      h · q − K_max = h · (2h − 2)/3 − (h − 1)/3 = (2h − 1)(h − 1)/3 = (B − 1)(B − 2)/6 = M(B).

  Partition the `M(B)` canonical gap pairs `(d_1, d_2)` by `d_1`:
  1. *Left piece (`1 ≤ d_1 ≤ q`):* Since `2 d_1 + d_2 ≤ B − 1` is implied by `d_1 + 2 d_2 ≤ B` whenever `d_1 ≤ q`,
     each row `d_1 ∈ [1, q]` consists of `1 ≤ d_2 ≤ ⌊(B − d_1)/2⌋ = h − ⌈d_1 / 2⌉`. Pairing consecutive rows
     `d_1 = 2k − 1` and `d_1 = 2k` (`k ∈ [1, K_max]`), both rows have length `h − k` (each leaving `k` empty slots
     `x ∈ [h − k, h − 1]` inside a width-`h` row).
  2. *Right piece (`q + 1 ≤ d_1 ≤ h − 1`):* Putting `k = h − d_1 ∈ [1, K_max]` (since `h − 1 − q = (h − 1) − (2h − 2)/3 = (h − 1)/3 = K_max`),
     the inequality `2 d_1 + d_2 ≤ B − 1` dominates, giving `1 ≤ d_2 ≤ B − 1 − 2(h − k) = 2k − 1`.
  3. *Rectangle folding into `[0, M(B))`:* For any `t_v ∈ [0, M(B))`, split `t_v = h · y + x` by free binary wiring
     (`x ∈ [0, h)`, `y ∈ [0, q)`), and put `k = ⌊y / 2⌋ + 1 ∈ [1, K_max]` and `par = y mod 2 ∈ {0, 1}`:
     - **Case 1 (`x < h − k`):** map to Left piece `(d_1, d_2) = (y + 1, x + 1)` (`d_1 ∈ [1, q], d_2 ∈ [1, h − k]`).
     - **Case 2 (`x ≥ h − k, par = 0`):** map to Right piece `(d_1, d_2) = (h − k, h − x)` (`d_2 ∈ [1, k]`).
     - **Case 3 (`x > h − k, par = 1`):** map to Right piece `(d_1, d_2) = (h − k, k + h − x)` (`d_2 ∈ [k + 1, 2k − 1]`).
     - **Case 4 (`x = h − k, par = 1`):** Notice that `t_v = h · (q − 1) + (h − K_max) = h · q − K_max = M(B)` sits
       immediately past `[0, M(B))`, so inside `[0, M(B))` there are exactly `K_max − 1` unfilled slots
       `(y = 2k − 1, x = h − k)` (`k = 1, …, K_max − 1`), matching bijectively the `K_max − 1` right-piece pairs of
       row `d_1 = h − K_max` whose slots `(y = q − 1, x = h − K_max + 1, …, h − 1)` lie at `t_v > M(B)`. Map
       `(y = 2k − 1, x = h − k)` to `(d_1, d_2) = (h − K_max, K_max + k)` (`d_2 ∈ [K_max + 1, 2K_max − 1]`).

  Combining `a = s mod B` (free `p`-bit slice) and `t_v = ⌊s / B⌋ ∈ [0, M(B))` yields the exact bijection
  `s ∈ [0, C(B, 3)) ↦ (u(s), v(s), w(s)) = (a, (a + d_1) mod B, (a + d_1 + d_2) mod B)` onto all `H = C(B, 3)`
  3-subsets of `Z_B` (with ordered pairwise-distinct coordinates `u(s), v(s), w(s)`).

### 1.2 Database indexing and protocol over `F_2`

Partition `m = B · L_blk` formal variables into `B` disjoint blocks of `L_blk = 2^t` variables: `y[blk, x_b]` for
`blk ∈ [B], x_b ∈ [L_blk]` (flat position `q = blk · L_blk + x_b`). Index a database `x ∈ {0, 1}^{n_0}`
(`n_0 = H · L_blk^3`) by `i ∈ [n_0]` via binary bit-slicing with zero arithmetic:

    i = a_0 + L_blk · (a_1 + L_blk · (a_2 + L_blk · s)),   a_0, a_1, a_2 ∈ [L_blk],  s ∈ [H].

Bit `x[i]` is the coefficient of the degree-3 monomial `y[u(s), a_0] · y[v(s), a_1] · y[w(s), a_2]` in

    F(y) = ⊕_{s=0}^{H−1} ⊕_{a_0, a_1, a_2 ∈ [L_blk]} x[s, a_0, a_1, a_2] · y[u(s), a_0] · y[v(s), a_1] · y[w(s), a_2],

whose support is the weight-3 indicator `v(i) ∈ {0, 1}^m` equal to `1` at the three pairwise-distinct positions
`q_0 = u(s)·L_blk + a_0`, `q_1 = v(s)·L_blk + a_1`, `q_2 = w(s)·L_blk + a_2`.

- **Preprocess (`Preprocess_1, Preprocess_2`):** Both servers store `x` verbatim (`S_j = n_0`, `G_P,j = 0`) in
  `R_j = ⌈n_0 / w⌉` 4 KiB blocks.
- **Query (`Query(i; u)`):** On `i = (a_0, a_1, a_2, s)` and uniform `u ∈ {0, 1}^m`, compute `oh = v(i) ∈ {0, 1}^m`
  via `build_query_cyclic(p, t)`, send `q_1 = u` to server 1 (free wiring) and `q_2 = u ⊕ oh` to server 2 (`C_q,j = m`),
  and retain `oh` as local state.
- **Answer (`Answer_j(q_j)`):** Server `j` reads all `R_j = ⌈n_0 / w⌉` blocks sequentially (`B_j = R_j`, `U_j = n_0`,
  `0` address gates) and returns the `m`-bit gradient `a_j = (∂F/∂y_0(q_j), …, ∂F/∂y_{m−1}(q_j))` (`C_a,j = m`).
- **Reconstruct (`Reconstruct(oh, a_1, a_2)`):** Output `out = ⊕_{q=0}^{m−1} (oh[q] ∧ (a_1[q] ⊕ a_2[q]))`.

## 2. Correctness (`ε_c = 0`) and Privacy (`ε_p = 0`)

- **Correctness:** Because `s ↦ {u(s), v(s), w(s)}` is a bijection onto all `C(B, 3)` 3-subsets of `[B]`, `F` is a
  sum over all `n_0` distinct cross-block degree-3 monomials `M_e(y) = y_{e_1} y_{e_2} y_{e_3}`. For target triple
  `Q = {q_0, q_1, q_2}` (`|Q| = 3`), `out = ⊕_{q ∈ Q} (D[q](u) ⊕ D[q](u ⊕ 1_Q)) = ⊕_e x[e] · Φ_e(u)`. Every monomial
  `e ≠ Q` has `|Q ∩ e| ∈ {0, 1, 2}` and gives `Φ_e(u) = 0` over `F_2` (`|Q ∩ e| = 0`: empty sum; `|Q ∩ e| = 1`:
  `u_{r_1} u_{r_2} ⊕ u_{r_1} u_{r_2} = 0`; `|Q ∩ e| = 2`: `u_r ⊕ u_r = 0`), while `e = Q` gives
  `(u_{q_1} ⊕ u_{q_2} ⊕ 1) ⊕ (u_{q_0} ⊕ u_{q_2} ⊕ 1) ⊕ (u_{q_0} ⊕ u_{q_1} ⊕ 1) = 1`. Thus `out = x[i]` identically.
- **Privacy:** `q_1 = u` and `q_2 = u ⊕ v(i)` are each marginally uniform on `{0, 1}^m` for every index `i` (`ε_p = 0`).

## 3. Exact circuit constructions, gate counts, and §5 kind-3 irredundancy

All circuits use only 2-input Boolean gates (`B_2`) with **zero standalone NOT gates**.

### 3.1 Preprocess: `G_P,j = 0`, `S_j = n_0`

Both servers store `x` directly without transformation.

### 3.2 Query: `G_Q = U_cyclic(p) + 2·B + (4·B + 2)·t + B · GDec(t) + m`

`build_query_cyclic(p, t)` receives the `3t + ⌈log₂ H⌉` index bits `(a_0, a_1, a_2, s)` and `m` coins `u`:

1. **Cyclic 3-subset unranker `build_cyclic_unrank3_into(p)` (`U_cyclic(p)` gates, `0` NOTs):**
   Slice `s` freely into `a = s[0..p−1]`, `x = s[p..2p−2]` (`p − 1` bits), `par = s[2p−1]`, and `y_hi = s[2p..]`
   (exact width `(K_max − 1).bit_length() = p − 2` for all odd `p ≥ 5`, since `2^{p−3} < (2^{p−1} − 1)/3 − 1 < 2^{p−2}`),
   and set `y = [par] ∥ y_hi`. Using exact algebraic identities valid for **every odd `p ≥ 5`**:
   - *Threshold `ge_h = [x + k ≥ h]` and equality `eq_h_ge`:* Since `y_hi < K_max = (h − 1)/3 < h/2`, bit `p − 2` of
     `y_hi` is identically `0`. Computing `(xpk_lo, c_top) = x[0..p−3] + y_hi + 1` (`p − 2` sum bits + carry `c_top`)
     gives `ge_h = x[p − 2] ∧ c_top` exactly. Whenever `ge_h = 1`, `h ≤ x + y_hi + 1 < h + K_max < 3h/2`, so bit
     `p − 2` of `(x + k) mod h` is identically `0` and `x + k = h ⇔ xpk_lo = 0`; hence `eq_h_ge = ⋀_{i=0..p−3} ¬xpk_lo[i]`
     equals `[x + k = h]` on all `ge_h = 1` inputs (and `is_hole_ge = par ∧ eq_h_ge` equals Case 4 whenever `ge_h = 1`).
   - *First gap `d_1` (`p − 1` bits):* Compute `y_p1 = y + 1` (`q.bit_length() = p − 1` bits). For each `i ∈ [0, p − 2]`,
     `h − k = (h − 1) − y_hi = ¬y_hi` (with bit `p − 2` equal to `1`), so
     `d_1[i] = MUX(ge_h, y_p1[i], MUX(is_hole_ge, ¬y_hi[i], ((h − K_max) ≫ i) & 1))`.
   - *Cumulative gap `d_{12} = d_1 + d_2` (`p` bits):* Notice that in Case 3 (`par = 1, x > h − k`) we have
     `d_{12} = (h − k) + (k + h − x) = B − x`, and in Case 4 (`par = 1, x = h − k`) we ALSO have
     `d_{12} = (h − K_max) + (K_max + k) = h + k = 2h − x = B − x`! Thus Cases 3 and 4 share the exact same `d_{12}`:
     - *Case 1 (`ge_h = 0`):* `d12_c1 = (y + 1) + (x + 1)`. Compute `(d12_c1_lo, c_d12) = y_p1[0..p−3] + x[0..p−3] + 1`
       and `d12_c1_pm2 = y_p1[p − 2] ⊕ x[p − 2] ⊕ c_d12`. Because `ge_h = 0` implies `x + y_hi + 1 ≤ h − 1` and
       `y_hi + par + 1 ≤ K_max + 1 ≤ (h + 2)/3 < h/2` (for all `h ≥ 16`), we have `d12_c1 < 3h/2`, so
       `d12_c1_pm2 = 1 ⇒ d12_c1[p − 1] = 0`, while `d12_c1_pm2 = 0 ⇒ maj(x[p−2], y_p1[p−2], c_d12) = x[p−2] ∨ c_d12`.
       Moreover, when `ge_h = 1`, `x[p − 2] = 1`, so `d12_c1_msb_eff = x[p − 2] ∨ c_d12 = 1` automatically!
     - *Cases 2–4 (`ge_h = 1`):* In Case 2 (`par = 0`), `d12_r = B − (x + k) = (0, 1, ¬xpk_lo) + 1`, giving
       `(d12_r[p − 1], d12_r[p − 2]) = (1, 0)` when `eq_h_ge = 1` (`d12_r = h`) and `(0, 1)` when `eq_h_ge = 0`
       (`d12_r ∈ (h/2, h)`). In Cases 3–4 (`par = 1`), `d12_r = B − x ∈ (h, 3h/2)`, giving `(1, 0)`. Thus in ALL
       right-piece cases, `d12_r_msb = par ∨ eq_h_ge` and `d12_r[p − 2] = ¬d12_r_msb` identically! The low `p − 2`
       bits are `pre_inc + 1`, where `pre_inc[0] = ¬xpk_lo[0] ⊕ (par ∧ ¬y_hi[0])` (since `¬xpk_lo[0] ⊕ ¬x[0] = ¬y_hi[0]`),
       and for `1 ≤ i ≤ p − 3`, `pre_inc[i] = MUX(par, ¬xpk_lo[i], ¬x[i])` — simplified at `i = p − 3` to
       `¬par ∧ ¬xpk_lo[p − 3]` whenever `K_max − 1 ≤ h/4` (which holds at `p = 5`, where `ge_h = 1, par = 1` forces
       `y_hi ≤ K_max − 2 = 3`, `k ≤ 4`, `x ≥ 12`, hence `¬x[2] = 0`).
     - Combining gives `d12_lo[i] = MUX(ge_h, d12_c1_lo[i], d12_r_lo[i])` (`i < p − 2`),
       `d12_pm2 = MUX(ge_h, d12_c1_pm2, ¬d12_r_msb)`, and `d12_pm1 = d12_c1_msb_eff ∧ ¬d12_pm2` (exact in all cases!).
   - *Modular block sums & decoders:* `v = (a + d_1) mod B`, `w = (a + d_{12}) mod B` (`p`-bit ripple adders), followed
     by three zero-NOT decoders `_ldec_pow2(a)`, `_ldec_pow2(v)`, `_ldec_pow2(w)` producing `sel0, sel1, sel2 ∈ {0, 1}^B`.
   - For `p = 5` (`B = 32`), `U_cyclic(5) = 253` gates (`0` NOTs), exhaustively verified across ALL `4,960` triples with
     **zero dead, zero constant, zero own-input, and zero global non-descendant wire replacements (`FULL_GLOBAL_ODC = 0`)**!
2. **Block enables & symmetric offset routing (`2·B + (4·B + 2)·t` gates):**
   Compute `d01 = a_0 ⊕ a_1` (`t` XORs) and `d02 = a_0 ⊕ a_2` (`t` XORs). For each block `blk ∈ [B]`:
   `en[blk] = (sel0[blk] ∨ sel1[blk]) ∨ sel2[blk]` (`2` OR gates) and
   `idx_u[blk, j] = (a_0[j] ⊕ (sel1[blk] ∧ d01[j])) ⊕ (sel2[blk] ∧ d02[j])` (`4t` gates; since `sel0, sel1, sel2` are
   pairwise disjoint, this equals `a_0, a_1, a_2` when `sel0, sel1, sel2 = 1`). By cyclic symmetry over `Z_B`, every
   block `blk ∈ [B]` takes all three roles `(u, v, w)` equally often across `s ∈ [H]`.
3. **Recursive gated power-of-two decoders (`B · GDec(t)` gates):**
   For each block `blk ∈ [B]`, `_lgdec_pow2(en[blk], idx_u[blk])` computes `oh[blk, j] = en[blk] ∧ [idx_u[blk] = j]`
   in `GDec(t)` gates (`GDec(1) = 2`, `GDec(t) = GDec(⌊t/2⌋) + Dec_pow2(⌈t/2⌉) + 2^t`, giving `GDec(1..7) =
   2, 6, 14, 26, 50, 90, 166`, `0` NOTs).
4. **Masking (`m` gates):** `q_2[q] = u[q] ⊕ oh[q]` (`m` XOR gates).

Summing Stages 1–4 gives `G_Q = U_cyclic(p) + 2·B + (4·B + 2)·t + B · GDec(t) + m`. In `costs.small_case_test()`,
the complete composite circuit `build_query_cyclic(5, 1)` (`575` gates) is exhaustively verified across ALL
`4,960 · 8 = 39,680` indices for functional correctness (`oh, q_2`) and **zero restricted ODCs (`0` NOTs, `const = 0`,
`own = 0`)**, `GDec(t)` is verified globally ODC-free for all `t = 1..7`, and production `build_query_cyclic(5, 7)`
(`10,635` gates) is verified for exact gate count, `0` NOTs, 100% branch coverage (`branches_covered = true`), and
sampled functional accuracy.

### 3.3 Answer: `G_A,j = 4·n_0 + 4 · C(B − 1, 2) · L_blk^2 − m`

Because `s ↦ {u(s), v(s), w(s)}` is a bijection onto all `C(B, 3)` 3-subsets `{b_1 < b_2 < b_3}` of `[B]`, each
sorted triple `(b_1, b_2, b_3)` maps by free compile-time wire permutation to its unique database triple `s` and axis
permutation `(p_0, p_1, p_2)`. Server `j` reads all `R_j = ⌈n_0 / w⌉` blocks sequentially (`0` address gates) and runs
the exact 3-stage factored gradient circuit `build_answer(p, t)`:
1. `U[b_1, b_2, x_1, x_2]` (`0 ≤ b_1 < b_2 ≤ B − 2`): `2·n_0 − C(B − 1, 2)·L_blk^2` gates.
2. `V[b_2, b_3, x_2, x_3]` (`1 ≤ b_2 < b_3 ≤ B − 1`): `2·n_0 − C(B − 1, 2)·L_blk^2` gates.
3. `D_j[blk, x_p]`: `6·C(B − 1, 2)·L_blk^2 − m` gates.
Total: `G_A,j = 4·n_0 + 4 · C(B − 1, 2) · L_blk^2 − m` (`0` NOTs). Every product involves a distinct `(x_e, q_j[r])`
pair and every intermediate XOR computes a unique multilinear polynomial support over `(x, q_j)`. Verified mechanically
at `(p = 5, t = 1)` (`166,096` gates) in `costs.small_case_test()`.

### 3.4 Reconstruct: `G_R = 3·m − 1`

`build_reconstruct(m)` computes `d[q] = a_1[q] ⊕ a_2[q]` (`m` XORs), `p[q] = oh[q] ∧ d[q]` (`m` ANDs), and
`acc[q] = acc[q − 1] ⊕ p[q]` (`m − 1` XORs), totaling `3·m − 1` gates (`0` NOTs). Because `B = 2^p ≥ 32 ≥ 8` and
`L_blk = 2^t ≥ 2`, the identical global honest-execution non-descendant wire-replacement proof over `K_B^{(3)}`
applies unconditionally (setting `x = 0`, `x = e_Q` with `u = 0` and `u = 1_Q`, off-offset queries `x_q ⊕ 1`, and
4th-block witnesses `b' ∉ {b_1, b_2, p_q}`), and is mechanically verified across ALL `191` gates of `Reconstruct(64)`
at `(p = 5, t = 1)` in `costs.small_case_test()` with zero global replacements.

## 4. Exact evaluation of headline point `p5_t7` at `n = 10^{10}` (`pad`, `rules.md` §5.1)

Set `p = 5, t = 7` (`B = 32, L_blk = 128, H = C(32, 3) = 4,960, C(31, 2) = 465, m = 32 · 128 = 4,096`):
- `n_0 = 4,960 · 128^3 = 4,960 · 2,097,152 = 10,401,873,920 ≥ 10^{10}` (`pad`, `0` conversion overhead).
- `S = P = n_0 = 10,401,873,920` (`5·10^9 ≤ S ≤ 10^{14}`, `S = 1.0402n`).
- `R = B_blk = ⌈10,401,873,920 / 32,768⌉ = 317,440` (exact multiple: `32,768 · 317,440 = 10,401,873,920`).
- `G_A = 4(10,401,873,920) + 4(465)(16,384) − 4,096 = 41,607,495,680 + 30,474,240 − 4,096 = 41,637,965,824`.
- `W = 32,768 · 317,440 + 41,637,965,824 = 10,401,873,920 + 41,637,965,824 = 52,039,839,744`.
- `C = 4,096 + 4,096 = 8,192`.
- `U_cyclic(5) = 253`, `2·B = 64`, `(4·32 + 2)·7 = 910`, `32 · GDec(7) = 32 · 166 = 5,312`, `m = 4,096`.
- `G_Q = 253 + 64 + 910 + 5,312 + 4,096 = 10,635`.
- `G_R = 3 · 4,096 − 1 = 12,287`.
- `L = 10,635 + 12,287 = 22,922`.
- `C · L = 8,192 · 22,922 = 187,777,024`.

## 5. Native points & sources

- `costs.py` declares `p5_t7` (`p = 5, t = 7`, headline, `pad`), with no direct sums nominated.
- Extends complete-hypergraph `K_B^{(3)}` Woodruff–Yekhanin two-server PIR (`wy-kb3`) by replacing serial `O(B)` colex
  subset unranking (`U(32, 3) = 1,081`) with a closed-form `Z_{2^p}` cyclic-orbit bijection (`U_cyclic(5) = 253` gates,
  `0` NOTs, `0` global ODCs across all `4,960` triples) valid for every odd `p ≥ 5`.
