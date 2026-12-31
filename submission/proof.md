# Even-Dimension Half-Space-Plus-Overflow FD + `K_3` Triangle Direct-Sum PIR (`fd-halfspace-even`) at `n = 10^{10}`

> Written against `rules.md` revision 6.4, sections 2 to 8. This submission combines two self-contained theorems:
> Theorem 1 (`fd-halfspace-even`), an even-dimension `m = 2D` complement-folded half-space plus `(m - 1)`-bit
> colex-ranked overflow-slice finite-difference two-server PIR scheme for every odd integer `D ≥ 5`, and
> Theorem 2 (`tri-xor`), a `K_3` triangle pair-singleton two-server PIR scheme for every integer `q ≥ 0` and even
> `k ≥ 128`. Every cost below is exact for the circuits constructed in `costs.py`.

Notation. `w = 32,768 = 2^{15}` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` outside `0 ≤ b ≤ a`),
and `V(m, r) = Σ_{j=0..r} C(m, j)`. `[N] = {0, …, N − 1}`. All bit operations are over `F_2`: `⊕` is XOR, `∧` is AND,
`∨` is OR.

---

## 0. The theorems

**Theorem 1 (`fd-halfspace-even`).** For every odd integer `D ≥ 5`, putting `m = 2D`, `m_sub = m − 1 = 2D − 1`,
`r = (D − 1)/2`, `w = 32,768`, `n_0 = w · C(m, D)`, `M_even(D) = 2^{m − 1} + C(m − 1, D)`, and
`Z_even(D) = D · (M_even(D) − C(m, D)) = D · (2^{m − 1} − C(m − 1, D))`, there is a two-server information-theoretic
PIR scheme (`fd-halfspace-even`) for databases of `n_0` bits with perfect correctness (`ε_c = 0`, `kc = p`) and
perfect one-server privacy (`ε_p = 0`, `kp = p`), whose circuits have, for each server `j ∈ {1, 2}`:

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `w · M_even(D)` |
| `R_j` (read nodes) | `V(m, r)` |
| `B_j` (distinct blocks read) | `V(m, r)` |
| `U_j` (distinct stored bits used) | `w · V(m, r)` |
| `G_A,j` (answer gates) | `A_even(D)` |
| `G_P,j` (preprocessing gates) | `w · Z_even(D)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `w · V(m, r)` |

and, for the client:

    G_Q = Q_even(D),
    G_R = Σ_{s=2..r} C(m, s) + 2 · Pyr_even(D) + 2 · (V(m, r) − 1) + w · (4 · V(m, r) − 1) + 3 · (w − 1),

where `A_even(D)` and `Q_even(D)` are the exact procedure-defined reachable gate counts of the zero-NOT circuits
`build_answer_even(D)` (§3.2) and `build_query_even(D)` (§3.3) in `costs.py`, and
`Pyr_even(D) = 14 r^2 + 10 r + 1 + 2 · Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1) · (2 · min(r − s, m − 1 − p) + 1)`
is the exact closed-form gate count of the pruned monotone threshold pyramid `build_threshold_pyramid_even(D)` (§3.4).

**Theorem 2 (`tri-xor`).** For every integer `q ≥ 0` (putting `M = 2^q`, `B = M · w`, `n_0 = 3 B`) and every even
integer `k ≥ 128`, there is a two-server PIR scheme (`tri-xor`) for databases of `n_0` bits with perfect correctness
(`ε_c = 0`, `kc = p`) and exact one-server privacy error `ε_p = 2^{−k}` (`kp = k`), with:
- Server 1: `S_1 = 3 B`, `R_1 = B_1 = M`, `U_1 = C_a,1 = B`, `G_A,1 = 0`, `G_P,1 = 3 B`, `C_q,1 = 2`;
- Server 2: `S_2 = 3 B`, `R_2 = B_2 = M`, `U_2 = C_a,2 = B`, `G_A,2 = 0`, `G_P,2 = 0`, `C_q,2 = 2`;
- Client: `G_Q = 5 k + 9`, `G_R = 5 B − 3`.

**Corollary (Direct-sum headline point at `n = 10^{10}` bits: `4 × m14D7 + 97,150 × tri_q0_k128`).**
- `m14D7` (`D = 7, m = 14, r = 3`): `n_0 = 112,459,776`, `M_even(7) = 8,192 + 1,716 = 9,908`,
  `S_j = 324,665,344`, `R_j = B_j = V(14, 3) = 470`, `U_j = C_a,j = 15,400,960`, `G_A,j = 64,113`,
  `Z_even(7) = 45,332`, `G_P,j = 1,485,438,976`, `C_q,j = 14`, `G_Q = 631`, `G_R = 61,673,780`, `kc = kp = p`.
- `tri_q0_k128` (`q = 0, k = 128`): `n_0 = 98,304`, `S_j = 98,304`, `R_j = B_j = 1`, `U_j = C_a,j = 32,768`,
  `G_A,j = 0`, `G_P,1 = 98,304`, `G_P,2 = 0`, `C_q,j = 2`, `G_Q = 649`, `G_R = 163,837`, `kc = p, kp = 128`.
- Combining `a = 4` copies of `m14D7` and `b = 97,150` copies of `tri_q0_k128` via `direct_sum` (`rules.md` §5.3)
  covers `4 · 112,459,776 + 97,150 · 98,304 = 10,000,072,704 ≥ 10^{10}` bits and yields exact scored costs:

      W = 3,245,271,492,
      S = 10,848,894,976  (1.0849 n),
      C = 3,245,015,056,
      L = 16,163,752,729,
      P = 26,340,884,480.

---

## 1. Theorem 1 (`fd-halfspace-even`): Storage layout, protocol, correctness, and privacy

### 1.1 Exact half-space + `(m - 1)`-bit overflow-slice bijection for even `m = 2D`

Index the `n_0 = w · C(m, D)` database bits as `w = 32,768` independent copies (`u ∈ [w]`) of a degree-`D`
homogeneous multilinear polynomial over `F_2` in `m = 2D` variables:

    F_u(y) = ⊕_{S ⊆ [m], |S| = D} x[u, rank_colex(S)] · Π_{p ∈ S} y_p.

Whenever `|y| < D`, every degree-`D` monomial vanishes so `F_u(y) = 0`. Partition the `M_even(D)` nonzero evaluation
points `{y ∈ {0, 1}^{2D} : |y| ≥ D}` into two disjoint sets:
1. **Main half-space `H_main` (exact size `2^{m − 1} = 2^{2D − 1}`):**
   `H_main = {y ∈ {0, 1}^{2D} : |y| ≥ D + 1} ∪ {y ∈ {0, 1}^{2D} : |y| = D and y_{m − 1} = 1}`.
   Define `φ : {0, 1}^m → {0, 1}^{m − 1}` by `φ(y)_p = y_p ⊕ (~y_{m − 1})` (`0 ≤ p ≤ m − 2`).
   For every `v ∈ {0, 1}^{m − 1}`, its two preimages under `φ` are `y^{(1)} = (v, 1)` (weight `|v| + 1`) and
   `y^{(0)} = (~v, 0)` (weight `(2D − 1) − |v|`):
   - If `|v| ≥ D − 1`: `|y^{(1)}| ≥ D` with `y^{(1)}_{m − 1} = 1`, so `y^{(1)} ∈ H_main`; meanwhile
     `|y^{(0)}| ≤ D` with `y^{(0)}_{m − 1} = 0`, so `y^{(0)} ∉ H_main`.
   - If `|v| ≤ D − 2`: `|y^{(1)}| ≤ D − 1`, so `y^{(1)} ∉ H_main`; meanwhile `|y^{(0)}| ≥ D + 1`, so `y^{(0)} ∈ H_main`.
   Hence `φ` restricts to an **exact bijection** from `H_main` onto `{0, 1}^{m − 1}`, stored at blocks `0 .. 2^{m − 1} − 1`.
2. **Overflow slice `H_over` (exact size `C(m − 1, D)`):**
   `H_over = {y ∈ {0, 1}^{2D} : |y| = D and y_{m − 1} = 0}`.
   Every `y ∈ H_over` has `y_{m − 1} = 0` and prefix `y_{0..m−2} ∈ {0, 1}^{m − 1}` of exact Hamming weight `D`.
   Its colex rank `rank_colex(y_{0..m−2}, m − 1, D) ∈ [0, C(m − 1, D))` maps `H_over` bijectively onto blocks
   `2^{m − 1} .. 2^{m − 1} + C(m − 1, D) − 1`. Note `C(2D − 1, D) = C(2D, D)/2 < 2^{2D − 2} < 2^{m − 1}` for all
   `D ≥ 5`, so `w_r = ⌈log₂ C(m − 1, D)⌉ ≤ m − 2 < m − 1` and the combined `m`-bit block address is simply:

       addr(y) = (1, rank_colex(y_{0..m−2}))   if y_{m − 1} = 0 and |y_{0..m−2}| = D,
               = (0, φ(y))                     otherwise.

   Total stored blocks per server: `M_even(D) = 2^{m − 1} + C(m − 1, D)`, hence `S_j = w · M_even(D)`.

### 1.2 Static pairwise distinctness of all `V(m, r)` read addresses (`B_j = R_j`, `U_j = w · V(m, r)`)

On query `q_j ∈ {0, 1}^m`, server `j` reads block `addr(q_j ⊕ 1_E)` for every subset `E ⊆ [m]` with `|E| ≤ r = (D − 1)/2`.
Suppose `E_1 ≠ E_2` (`|E_1|, |E_2| ≤ r`), and put `y_1 = q_j ⊕ 1_{E_1}`, `y_2 = q_j ⊕ 1_{E_2}`. Then
`1 ≤ d_H(y_1, y_2) = |E_1 Δ E_2| ≤ 2r = D − 1 < 2D = m`.
- If `addr(y_1)` and `addr(y_2)` have different top bits (`is_over`), they differ.
- If both have `is_over = 1`, injectivity of `rank_colex` on `H_over` implies `y_1 = y_2`, impossible.
- If both have `is_over = 0`, `φ(y_1) = φ(y_2)` implies `y_2 ∈ {y_1, ~y_1}`; `y_2 = y_1` is impossible since `E_1 ≠ E_2`,
  and `y_2 = ~y_1` requires `d_H(y_1, y_2) = m`, impossible since `d_H(y_1, y_2) ≤ D − 1 < m`.
Therefore all `V(m, r)` read addresses are **statically pairwise distinct** for every `q_j ∈ {0, 1}^m`, giving
`R_j = B_j = V(m, r)` and `U_j = w · V(m, r)`.

### 1.3 Protocol, correctness (`ε_c = 0`), and privacy (`ε_p = 0`)

- **Query(`i = (s, u); z`):** Unrank `s ∈ [C(m, D)]` to the indicator `v = 1_S ∈ {0, 1}^m` (`|S| = D`) via
  `build_unrank(m, D)`. Set `q_1 = z` (uniform on `{0, 1}^m`, free wiring) and `q_2 = z ⊕ v` (`C_q,j = m`).
  Retain `(v, q_1, q_2, u)`.
- **Answer_j(`q_j`):** Compute the `V(m, r)` `m`-bit addresses `addr(q_j ⊕ 1_E)` via `build_answer_even(D)`, read each
  4 KiB block `DS_j[addr(q_j ⊕ 1_E)]`, and return all `V(m, r)` blocks (`C_a,j = w · V(m, r)`).
- **Reconstruct(`v, q_1, q_2, u, a_1, a_2`):** Compute `m_E = Π_{p ∈ E} v_p` for `|E| ≤ r` and the threshold masks
  `g_j[E] = [|q_j ⊕ 1_E| ≥ D]` via two pruned monotone pyramids `build_threshold_pyramid_even(D)`. Since `F_u(y) = 0`
  whenever `|y| < D` and `DS_j[addr(y)] = F(y)` whenever `|y| ≥ D`, the masked block `g_j[E] ∧ a_j[E]` equals
  `F(q_j ⊕ 1_E)` identically. Because `D = 2r + 1` is odd, every subset `A ⊆ S` (`|S| = D`) has either `|A| ≤ r` or
  `|S \ A| ≤ r` (never both), so:

      ⊕_{|E| ≤ r} m_E · (F(q_1 ⊕ 1_E) ⊕ F(q_2 ⊕ 1_E))
        = ⊕_{A ⊆ S, |A| ≤ r} F(z ⊕ 1_A) ⊕ ⊕_{A ⊆ S, |A| ≤ r} F(z ⊕ 1_{S \ A})
        = ⊕_{A ⊆ S} F(z ⊕ 1_A) = (Δ_S F)(z) = x[·, s].

  A binary MUX tree selects bit `u` of `x[·, s]`, giving `out = x[u, s]` with probability `1` (`ε_c = 0`).
- **Privacy (`ε_p = 0`):** `q_1 = z` and `q_2 = z ⊕ 1_S` are each marginally uniform on `{0, 1}^m`.

---

## 2. Theorem 2 (`tri-xor`): `K_3` triangle pair-singleton PIR

Partition `n_0 = 3 B` bits (`B = M w, M = 2^q`) into three `B`-bit blocks `(A, B_blk, C)` indexed by `(t, o) ∈ [3] × [B]`.
- **Preprocess:** Server 1 stores `(B_blk ⊕ C, A ⊕ C, A ⊕ B_blk)` (`S_1 = 3 B`, `G_P,1 = 3 B` XOR gates); Server 2 stores
  `(A, B_blk, C)` verbatim (`S_2 = 3 B`, `G_P,2 = 0`).
- **Query(`(t, o); z ∈ {0, 1}^k`):** Encode trits `{0, 1, 2}` as `{(0,0), (1,0), (0,1)}`. Convert each coin pair
  `(z_{2j}, z_{2j+1})` to a trit via `(z_{2j} ∧ ~z_{2j+1}, z_{2j+1} ∧ ~z_{2j})` (`k` gates) and sum all `k/2` trits
  mod `3` in a binary tree of `(k/2 − 1)` 8-gate `add_mod3` modules (`4k − 8` gates) to obtain `r ∈ {0, 1, 2}` with
  exact distribution `((2^k + 2)/3, (2^k − 1)/3, (2^k − 1)/3) / 2^k` (total variation distance `2^{−k}` between any
  two shifts mod `3`!). Compute `q_1 = (t − r) mod 3` (`8` gates), `q_2 = (t + r) mod 3` (`8` gates), and
  `use_a1 = r_0 ∨ r_1` (`1` gate): exact total `G_Q = k + (4k − 8) + 8 + 8 + 1 = 5k + 9` gates (`0` NOTs).
- **Answer:** Each server reads block `q_j ∈ [3]` (`R_j = B_j = M`, `U_j = C_a,j = B`, `G_A,j = 0`).
- **Reconstruct:** Compute `w_u = a_2[u] ⊕ (use_a1 ∧ a_1[u])` for `u ∈ [B]` (`2 B` gates: when `r = 0`, `a_2` is block `t`;
  when `r ∈ {1, 2}`, `a_1 ⊕ a_2` cancels the other two blocks leaving block `t`!) and select `w_o` via a `3(B − 1)`-gate
  binary MUX tree: exact total `G_R = 5 B − 3` gates (`0` NOTs).

---

## 3. Exact gate counts and §5 kind-3 irredundancy for Theorem 1

All circuits use only 2-input `B_2` gates with **zero standalone NOT gates**.

### 3.1 Preprocess: `G_P,j = w · Z_even(D)`

For each of the `w` copies, the 1-bit subset zeta transform (`build_preprocess_even_1bit(D)`) propagates the degree-`D`
layer upward across dimensions `p = 0, …, m − 1`, performing one XOR per `(p, t, y)` with `1 ≤ t ≤ min(D, m − p)` and
`|y_{0..p−1}| > D − t`. Summing yields exact gate count:

    Z_even(D) = Σ_{p=0}^{m−1} Σ_{t=1}^{min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t))
              = D · Σ_{j=D+1}^{2D} C(2D, j) = D · (2^{2D − 1} − C(2D − 1, D)).

(At `D = 5`: `1,930`; at `D = 7`: `45,332`.) Each output is a distinct subset sum of independent inputs `x`.

### 3.2 Answer: `G_A,j = A_even(D)` (`build_answer_even(D)`)

`build_answer_even(D)` computes all `V(m, r)` `m`-bit read addresses `addr(q_j ⊕ 1_E)` with trie-shared exact-carry
colex ranking on the `m_sub = 2D − 1` prefix bits `y_{0..m−2}`:
- `base0[p] = q_p ⊕ (~q_{m − 1})` (`m − 1` gates), so `φ(q ⊕ 1_E)[p]` is `base0[p]` with compile-time polarity flip
  `((p ∈ E) ⊕ (m − 1 ∈ E))` (`0` extra gates).
- Memoized exact-weight indicators `get_eq(p, A, k) = [|(q ⊕ 1_A)_{0..p−1}| = k]` and trie-shared colex rank
  `get_S(p, A) = rank_colex((q ⊕ 1_A)_{0..p−1})` (`p = 3, …, m_sub`), using exact bit-level carry reachability
  (`analyze_adder_step_even`, `_exact_add_step`) over all observable weight-`D` prefixes. Notice every `E` with
  `m_sub ∉ E` (`|E| ≤ r − 1`) shares `get_eq(m_sub, A_lo, D)` and `get_S(m_sub, A_lo)` with `E ∪ {m_sub}`!
- For each `E`, `is_over = (~y_{m − 1}) ∧ get_eq(m_sub, A_lo, D)` is output bit `m − 1`; low bits `p < w_r` use
  `φ_p ⊕ (is_over ∧ (φ_p ⊕ rk[p]))` (`3` gates), while top bits `w_r ≤ p < m − 1` (where `rk[p] = 0` identically)
  use `(~is_over) ∧ φ_p` (`1` gate).
Exact gate counts: `A_even(5) = 4,828` (`0` NOTs, `0` ODCs exhaustively on all `1,024` inputs),
`A_even(7) = 64,113` (`0` NOTs, `0` ODCs exhaustively on all `16,384` inputs of the `E = ()` cone).

### 3.3 Query: `G_Q = Q_even(D)` (`build_query_even(D)`)

Unranks `s ∈ [C(2D, D)]` via the uniform structural colex unranker `build_unrank(2D, D)` and masks `q_2 = z ⊕ 1_S` in
`m = 2D` XOR/XNOR gates (`0` standalone NOTs). Exact counts: `Q_even(5) = 256`, `Q_even(7) = 631`.

**Whole-range proof of simulation invariants (I1)–(I3) for `build_unrank(m, D)` (all `m = 2D`, odd `D ≥ 5`):**
At compile time `build_unrank` tracks physical state flags `τ_t` (`t ∈ T ⊆ {1..D}`), a residual bus `s` of width
`b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉`, sound sorted interval over-approximations `I_{t*}` (`bus_iv[t*]`, merged and
soundly collapsed to enclosing hulls beyond `IV_CAP = 8` / `BLOCK_CAP = 4`), active Rule-4b shift sets `P_{t*}`
(`pending_shifts[t*]`), and MSB-only flags `r4b_msb_only[t*]`. For any valid rank `s_0 ∈ [0, C(m, D))`, let `S` be the
`s_0`-th `D`-subset in colex order, and at the start of step `p ∈ {m − 1, …, 0}` let `t* = |S ∩ {0, …, p}|` and
`r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Downward induction on `p = m − 1, …, 0` preserves:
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
  under interval exclusion, omitting OR gates on `M_skip` computes `[x & ¬M_skip ≥ C(p, t)]`, which is `0` since
  `_max_masked_on_interval` upper-bounds `x & ¬M_skip < C(p, t)` (or `max(x) < 2^{w_t − 1}` under `only_msb_ge`);
  under `t = 1` dominance (`t* ≥ 1`), `c_{w_1} = 1 ⇒ ι_{t*} = 1`, `t = 1` never modifies `s`, and `stay_1 = 0`.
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
    `_shift_blk` soundly covers both unshifted/dropped (`y` and `y + 2^{sj}`) and retained
    (`(r* − c_{ab}) + 2^{j_1} = (s_lo − c_{ab}) mod 2^{r_{ab}}`) executions. ∎

### 3.4 Reconstruct: `G_R = Σ_{s=2..r} C(m, s) + 2 · Pyr_even(D) + 2(V(m, r) − 1) + w(4 V(m, r) − 1) + 3(w − 1)`

1. Monomials `m_E` (`2 ≤ |E| ≤ r`): `Σ_{s=2..r} C(m, s)` AND gates.
2. Two pruned monotone threshold pyramids `build_threshold_pyramid_even(D)`:
   - Pruned 1-bit DP for `F[(), t] = [|q| ≥ t]` (`t ∈ [D − r, D + r]`, `m = 2D = 4r + 2` rows): exact gate count
     `14 r^2 + 10 r + 1` (`77` at `r = 2`, `157` at `r = 3`, `265` at `r = 4`).
   - Monotone 2-gate pyramid steps `F[(E, t)] = F[(E', t + 1)] ∨ (~q_p ∧ F[(E', t − 1)])` (`|E| = 1..r`,
     `rad = min(r − s, m − 1 − p)`): exact gate count `2 · Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1) · (2 rad + 1)`
     (`146` at `r = 2`, `1,350` at `r = 3`). Total per pyramid `Pyr_even(D)`: `223` (`D = 5`), `1,507` (`D = 7`).
3. Effective masks `e_j[E] = m_E ∧ g_j[E]` (`E ≠ ()`): `2(V(m, r) − 1)` AND gates.
4. Word accumulation across `w` copies: `w · (4 V(m, r) − 1)` gates (`2 V(m, r)` ANDs + `(2 V(m, r) − 1)` XORs per bit).
5. Binary MUX tree selecting bit `u ∈ [w]`: `3(w − 1)` gates.

---

## 4. Verification summary (`costs.py` `small_case_test`)

Running `costs.py` with `{"mode": "small_case_test"}` under `python3 -W error` verifies:
1. Whole-range unrank invariant `(I1)–(I3)` plus **EXHAUSTIVE ALL-VALID-INPUT functional reference checks** over
   EVERY SINGLE complete `(rank, coin)` input pair — ALL `252 × 1,024 = 258,048` inputs of `Query_even(5)` AND ALL
   `3,432 × 16,384 = 56,229,888` inputs of production `Query_even(7)` (100% of the entire `(rank, coin)` input
   domain, zero sampling!) — plus ODC checks (`0` NOTs, `0` ODCs).
2. Exact `Preprocess(D = 5)` gate count (`1,930`, `0` NOTs) and exhaustive storage bijection check on all `M_even(D)`
   nonzero blocks for both `D = 5` (`638`) and `D = 7` (`9,908`).
3. **EXHAUSTIVE functional reference checks** on `Answer_even(5)` (all `1,024 × 56 = 57,344` `(query, read)` pairs)
   AND production `Answer_even(7)` (all `16,384 × 470 = 7,700,480` `(query, read)` pairs), plus exhaustive ODC checks
   on `Answer_even(5)` (`4,828` gates, all `1,024` inputs) and `Answer_even(7)` (`E = ()` cone across all `16,384`
   inputs, `0` NOTs, `0` ODCs).
4. Full end-to-end 2-server PIR execution and exact `Reconstruct` gate count on `D = 5` (`k_copies = 4`), exact
   `Pyr_even(7) = 1,507` check, exhaustive `tri-xor` query/reconstruct/privacy/global-ODC checks (`k = 2, 4, 6, 8, 128`),
   and `branches_covered = true` (every branch of production `PARAMS = [7]` fires inside circuits exhaustively
   functionally verified above).

---

## 5. Relation to published work

- **Published foundations.** Two-server information-theoretic PIR originates with Chor, Goldreich, Kushilevitz, and
  Sudan (1995/1998), and preprocessing PIR with Beimel, Ishai, and Malkin (2000). Odd-degree finite-difference
  polynomial evaluation over `F_2` with 4 KiB block packing follows Henzinger–Ragavan (odd-degree finite-difference
  two-server PIR) and Woodruff–Yekhanin (2005) multilinear derivative techniques.
- **What is new here.** Theorem 1 (`fd-halfspace-even`) extends complement-folded half-space finite-difference storage
  to **even dimension `m = 2D`** (where the middle layer `|y| = D` is closed under complementation `y ↔ ~y`), via the
  exact disjoint partition `H_main = {|y| ≥ D + 1} ∪ {|y| = D, y_{m−1} = 1}` (bijectively folded by `φ` into `2^{m−1}`
  blocks) and `H_over = {|y| = D, y_{m−1} = 0}` (indexed by `(m − 1)`-bit colex ranking directly into `C(m − 1, D) < 2^{m−1}`
  overflow blocks with zero offset addition and automatic `(E, E ∪ {m − 1})` trie sharing in `build_answer_even(D)`),
  together with the exact closed-form `Z_even(D) = D · (2^{2D − 1} − C(2D − 1, D))` and
  `Pyr_even(D) = 14 r^2 + 10 r + 1 + 2 Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1)(2 min(r − s, m − 1 − p) + 1)`.
  Theorem 2 (`tri-xor`) provides the exact `3`-block pair-singleton scheme (`S = n_0`, `R = 1`, `G_A = 0`, `kp = k`)
  combined with `m14D7` via `direct_sum` (`4 × m14D7 + 97,150 × tri_q0_k128`).
