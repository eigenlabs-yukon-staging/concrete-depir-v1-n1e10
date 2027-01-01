# Even-dimension half-space FD + triangle PIR with one-hot triangle reconstruction (`fd-halfspace-even-tri-kp`) at n = 10^10

> Rules revision 6.4. Theorem 1 is the `fd-halfspace-even` finite-difference scheme exactly as stated, built and tested in the
> earlier submission it comes from (its text, construction and code are reproduced unchanged below). Theorem 2 is the
> triangle pair-XOR scheme proved as one native point per size with a two-level one-hot reconstruction circuit
> (about 2 gates per received bit instead of 3). Because the nominated direct sums use a single copy of the
> Theorem 2 point, `Sel(Y, 1) = G_R,Y`, and the client work drops by 14–20% against the earlier direct sums that used
> tens of thousands of copies of a one-block triangle point, with W, S, C, P equal or lower.

Notation. `w = 32,768 = 2^{15}` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` outside `0 ≤ b ≤ a`),
and `V(m, r) = Σ_{j=0..r} C(m, j)`. `[N] = {0, …, N − 1}`. All bit operations are over `F_2`: `⊕` is XOR, `∧` is AND,
`∨` is OR.

---

Additional notation for Theorem 2 (from the one-hot submission): $[P]$ is 1 if $P$ holds and 0 otherwise. Indices are 0-based. $X[a, b)$ is the substring of positions
$a, \dots, b-1$. $\ell = \max(1, \lceil \log_2 n_0 \rceil)$ is the index width (`index_width`). For a $b$-bit one-hot
decoder define

$$\mathrm{Dec}(1) = 0, \qquad \mathrm{Dec}(b) = 2^b + \mathrm{Dec}(\lceil b/2\rceil) + \mathrm{Dec}(\lfloor b/2\rfloor)\ (b \ge 2),$$

so $\mathrm{Dec}(15) = 32768 + \mathrm{Dec}(8) + \mathrm{Dec}(7) = 32768 + 288 + 180 = 33236$.
$D(n, m)$ denotes the reference divider count of rules §5 (`divmod_constant`, checker 6.3-fix9), whose closed form is
restated in costs.py as `D_ref` and checked there against the built circuit.

(The two-argument $D(n, m)$ is this divider count; the single letter $D$ in Theorem 1 is the polynomial degree.)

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

**Theorem 2 (tri-kp).** Let $w = 32768$ ($\beta = 15$), integers $T \ge 1$, $0 \le R \le w/2$, and an even
integer $k \ge 128$. Put $n_0 = 3wT + 2R$, $\tau = [R \ge 1]$, $J = T + \tau$. The scheme of §1B.1–§1B.4 (Theorem 2)
serves databases of $n_0$ bits with perfect correctness ($\varepsilon_c = 0$) and privacy error exactly
$\varepsilon_p = 2^{-k}$ for each server (declared `kp = k`), with

| quantity | server 1 | server 2 |
|---|---|---|
| $S_j$ | $3wT + R$ | $3wT + R$ |
| $R_j = B_j$ | $T + \tau$ | $T + \tau$ |
| $U_j$ | $wT + R$ | $wT + R$ |
| $G_{A,j}$ | $0$ | $0$ |
| $G_{P,j}$ | $3wT$ | $0$ |
| $C_{q,j}$ | $2$ | $2$ |
| $C_{a,j}$ | $wT + R$ | $wT + R$ |

$$G_Q = D(n_0, 3w) + 4k + 7, \qquad G_R = \mathrm{Dec}(\beta) + 4wT + \tau\,(4R - 1) + 3\,(J - 1).$$

**Corollary 1 (direct sum `4 × m14D7 + 1 × triKP_T97149_R12800_k128` at `n = 10^{10}`).** Applying
rules §5.3 (`direct_sum`) with `a = 4` copies of `X = m14D7` (Theorem 1, `n_X = 112,459,776`, perfect/perfect) and
`b = 1` copy of `Y = triKP_T97149_R12800_k128` (Theorem 2 with $T = 97149$, $R = 12800$, $k = 128$, `n_Y = 9,550,160,896`, kc perfect,
kp = 128) covers `4·112,459,776 + 9,550,160,896 = 10,000,000,000 ≥ 10^{10}`, has `ε_c = 0` and
`ε_p = 0 + 2^{-128}`, and achieves exact scored costs

    W = 3,245,271,492,  S = 10,848,809,472,  C = 3,244,995,088,  L = 12,980,586,281,  P = 26,340,700,672.

Compared with the earlier point `e9f846f` (`4 × m14D7 + 97,150 × tri_q0_k128`): W +0.00%, S -0.00%,
C -0.00%, **L -19.69%**, P -0.00%.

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

## 4. Verification summary for Theorem 1 (`costs.py` `small_case_test_even`)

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
   `Pyr_even(7) = 1,507` check,
   and `branches_covered = true` (every branch of production `PARAMS = [7]` fires inside circuits exhaustively
   functionally verified above).

---

## 1B. Scheme & proofs for Theorem 2 (`tri-kp`)

### 1B.1 Theorem 2: data structures and preprocessing

Split the first $3wT$ database bits into $3T$ blocks $X_b = x[bw, (b+1)w)$, $b < 3T$, grouped in rows: row
$m < T$ consists of the three blocks $X_{3m}, X_{3m+1}, X_{3m+2}$, called parts $0, 1, 2$ of the row. The last $2R$
bits form the tail $x[3wT, 3wT + 2R)$.

* **Server 2** stores $DS_2 = x[0, 3wT) \,\|\, x[3wT + R, 3wT + 2R)$: block $b < 3T$ of $DS_2$ is $X_b$, and block
  $3T$ (present iff $R \ge 1$) holds the second half of the tail in its first $R$ positions. $S_2 = 3wT + R$,
  $G_{P,2} = 0$ (storing is charged in $S$).
* **Server 1** stores, for every row $m$ and part $v \in \{0,1,2\}$, block $3m + v$ equal to the *pair XOR*
  $P_{m,v} = X_{3m + (v+1) \bmod 3} \oplus X_{3m + (v+2) \bmod 3}$ (bitwise), and block $3T$ holds the first half of
  the tail, $x[3wT, 3wT + R)$, in its first $R$ positions. Computing the pair XORs takes exactly $3wT$ XOR gates
  (one per stored pair-XOR bit; the tail is a copy), so $G_{P,1} = 3wT$ and $S_1 = 3wT + R$.

Positions at or beyond $S_j$ in block $3T$ are not stored (they read as zeros, rules §1B.3).

### 1B.2 Theorem 2: query (client)

Input: the $\ell$ index wires $i$ (LSB first) and $k$ coins $z_0, \dots, z_{k-1}$. Procedure `build_query_A`:

1. $(\mathit{qd}, \mathit{rd}) \leftarrow$ `divmod_constant`$(i, 3w)$, the reference divider, verbatim
   ($D(n_0, 3w)$ gates). For $i < n_0$: $j = \lfloor i/3w\rfloor < J$ is the row (or $j = T$ for the tail), and
   $a = \lfloor (i \bmod 3w)/w \rfloor \in \{0,1,2\}$ is the part, given by the two wires $\mathit{rd}_\beta,
   \mathit{rd}_{\beta+1}$ (for tail indices $i \bmod 3w < 2R \le w$, so $a = 0$). The selector wires are the low
   $\lceil \log_2 J\rceil$ bits of $\mathit{qd}$.
2. Coin trit $r = (\sum_u z_u 2^u) \bmod 3$, as two wires in the standard trit encoding
   $0 \mapsto (0,0), 1 \mapsto (1,0), 2 \mapsto (0,1)$ (`build_coin_trit`): for each $t < k/2$ the leaf trit
   $z_{2t} - z_{2t+1} \equiv z_{2t}\cdot 4^t + z_{2t+1}\cdot 2\cdot 4^t \pmod 3$ is
   $(z_{2t} \wedge \neg z_{2t+1},\ \neg z_{2t} \wedge z_{2t+1})$ (2 gates); the $k/2$ leaves are summed mod 3 by a
   balanced tree of $k/2 - 1$ `add3` blocks. Gates: $k + 6(k/2 - 1) = 4k - 6$.
3. `add3`$(a, b)$ for trits $a = (a_0, a_1)$, $b = (b_0, b_1)$: $X_0 = a_0 \oplus b_0$, $X_1 = a_1 \oplus b_1$,
   $s_0 = (X_0 \vee a_1) \wedge \neg X_1$, $s_1 = (X_1 \vee a_0) \wedge \neg X_0$: 6 gates, correct on all 9 valid
   input pairs (checked exhaustively by the tests through every use).
4. $q_1 = $ `add3`$(a, -r)$ where $-r$ is $r$ with its two wires swapped (free), $q_2 = $ `add3`$(a, r)$
   (12 gates), and $\mathit{use} = r_0 \vee r_1 = [r \ne 0]$ (1 gate).

Query to server 1: the two wires of $q_1 = (a - r) \bmod 3$; to server 2: $q_2 = (a + r) \bmod 3$
($C_{q,j} = 2$). Client state: the index wires, the selector wires and $\mathit{use}$.
Total $G_Q = D(n_0, 3w) + (4k - 6) + 12 + 1 = D(n_0, 3w) + 4k + 7$. All $D(n_0, 3w)$ gates of the divider instance are
counted because all feed a used output: with $3w = 2^\beta \cdot 3$ the divider strips the $\beta$ low bits and
divides by 3, its remainder is $(\mathit{rd}_\beta, \mathit{rd}_{\beta+1})$ — both used — and in `divmod_constant`
every carry gate of a step feeds that step's comparison bit $\mathit{ge}$, every $\mathit{ge}$ feeds the step's
remainder update (at least the bit-0 XOR), and every remainder bit feeds the next step, so every divider gate reaches
the final remainder. No gate of steps 2–4 folds: their inputs are coin wires and divider outputs, none of which is a
constant (for $n_0 \ge 3w$ the remainder bits are gate outputs). The gates of the three sub-circuits have
pairwise different inputs, so the builder merges none of them; the small-case test checks the closed form against
the built circuit for 210 parameter sets and at the listed point itself (`query_count_A`).

### 1B.3 Theorem 2: answers

Server $j$ receives the trit $q_j \in \{0,1,2\}$ (2 wires). For every row $m < T$ it has one read node with offset
$q_j$ (two wires, unsigned) and constant base $3m$, reading block $3m + q_j \le 3T - 1$; if $R \ge 1$ it has one read
node at the constant address $3T$. No address arithmetic: $G_{A,j} = 0$. All addresses lie in
$[0, \lceil S_j/w\rceil)$ because $q_j \le 2$ on every execution. The answer is the concatenation of the $T$ blocks
read ($w$ bits each) followed by the first $R$ bits of block $3T$: $C_{a,j} = wT + R$, $R_j = B_j = T + \tau$ (one
read node per block; no two read nodes ever address the same block, since their bases differ by multiples of 3 and
offsets are $< 3$). Every wire of every read node is sent, so $U_j = wT + R$ (positions $\ge R$ of block $3T$ are not
stored).

### 1B.4 Theorem 2: reconstruction (two-level one-hot selection)

Inputs: index wires, $\mathit{use}$, the selector wires, answers $A_1 = (A_1[m][c])_{m<T, c<w} \| (A_1^t[p])_{p<R}$
and $A_2$ likewise. Procedure (`build_client_A`, after the query part):

1. **Low one-hot** $h = $ `build_onehot`$(i_0, \dots, i_{\beta-1})$: $2^\beta$ literals with $h[c] = [i \bmod w = c]$.
   For $b = 1$ the two literals are $\neg i_0, i_0$ (no gate). For $b \ge 2$: decode the low $\lfloor b/2\rfloor$ bits
   and the high $\lceil b/2\rceil$ bits recursively and output $h[v] = h_{lo}[v \bmod 2^{\lfloor b/2\rfloor}] \wedge
   h_{hi}[v \gg \lfloor b/2\rfloor]$, one gate per output with negated literals absorbed into the gate's table.
   Gates: exactly $\mathrm{Dec}(\beta)$ (each output gate has a distinct input pair, so nothing merges).
2. **Rows.** For each $m < T$: $s_1[m] = \bigoplus_{c<w} (h[c] \wedge A_1[m][c])$ and
   $s_2[m] = \bigoplus_{c<w} (h[c] \wedge A_2[m][c])$ (each $w$ ANDs and a chain of $w - 1$ XORs), then
   $t[m] = s_2[m] \oplus (\mathit{use} \wedge s_1[m])$. Gates: $T(2(2w - 1) + 2) = 4wT$.
3. **Tail** (iff $R \ge 1$): with $\theta = A_1^t \| A_2^t$ ($2R \le w$ bits; $\theta[p]$ is meant to be
   $x_{3wT + p}$), $t[T] = \bigoplus_{p < 2R} (h[p] \wedge \theta[p])$: $2R + 2R - 1 = 4R - 1$ gates.
4. **High selection**: output $y = $ `build_mux_tree`$((t[0], \dots, t[J-1]), \mathit{sel})$, the reference
   multiplexer tree, verbatim: $3(J - 1)$ gates $= M(J, 1)$.

$G_R = \mathrm{Dec}(\beta) + 4wT + \tau(4R - 1) + 3(J - 1)$. No gate of steps 1–4 can merge with another or with
a query gate: each has at least one input wire (an answer wire, a decoder literal pair or a chain wire) used by no
other gate of the same table. The small-case test compares the closed form with the built circuit's gate count for
210 parameter sets (all branches: $\beta = 1..5$, $T \in \{1,2,3,5,8\}$, $R \in \{0, 1, w/2\}$, $k \in \{2,4,6\}$).

#### 1B.4.1 Correctness of Theorem 2 (perfect)

Fix $x$, $i < n_0$ and the coins. *Tail index* ($i \ge 3wT$): $p = i - 3wT < 2R \le w$ and, since $w \mid 3wT$,
$i \bmod w = p$; $\lfloor i/3w\rfloor = T$, so the multiplexer returns $t[T] = \theta[p]$, which is
$x[3wT + p]$ by §1B.1 and §1B.3 (server 1 sends tail positions $[0,R)$, server 2 sends $[R, 2R)$ of the tail).
*Row index*: $i = 3wm + aw + c$ with $m < T$, $a \in \{0,1,2\}$, $c < w$. The multiplexer selects $t[m]$ and
$h$ selects column $c$, so $y = A_2[m][c] \oplus (\mathit{use} \wedge A_1[m][c])$. Server 2 sent
$X_{3m + q_2}$ and server 1 sent $P_{m, q_1}$ with $q_2 = a + r$, $q_1 = a - r$ (mod 3).
If $r = 0$: $\mathit{use} = 0$, $q_2 = a$, and $y = X_{3m+a}[c] = x_i$.
If $r \ne 0$: $\mathit{use} = 1$ and $P_{m, a - r} = X_{3m + (a - r + 1)} \oplus X_{3m + (a - r + 2)}$ (parts mod 3).
For $r = 1$ this is $X_{3m+a} \oplus X_{3m+a+1}$; for $r = 2$ it is $X_{3m+a-1} \oplus X_{3m+a} = X_{3m+a+2}
\oplus X_{3m+a}$. In both cases $P_{m,a-r} = X_{3m+a} \oplus X_{3m+(a+r)}$, so
$y = X_{3m+a+r}[c] \oplus X_{3m+a}[c] \oplus X_{3m+a+r}[c] = x_i$. Hence $\varepsilon_c = 0$.

#### 1B.4.2 Privacy of Theorem 2 ($\varepsilon_p = 2^{-k}$ exactly)

The integer $Z = \sum_u z_u 2^u$ is uniform on $[0, 2^k)$. With $k$ even, $2^k \equiv 1 \pmod 3$; write
$Q = (2^k - 1)/3$. Then $\Pr[r = 0] = (Q+1)/2^k$ and $\Pr[r = 1] = \Pr[r = 2] = Q/2^k$. Server 1's view is
determined by $q_1 = (a - r) \bmod 3$ (rules §7: its structure and coins do not depend on $i$), and server 2's by
$q_2 = (a + r) \bmod 3$. For index $i$ with part $a$, $q_j$ has the distribution of $r$ shifted by $\pm a$: it puts
mass $(Q+1)/2^k$ on $a$ and $Q/2^k$ on each other trit. For two indices with parts $a \ne a'$ the statistical
distance is $\tfrac12(1/2^k + 1/2^k) = 2^{-k}$, and it is 0 when $a = a'$. The row, column and tail position are not
sent. Hence $\varepsilon_p = 2^{-k}$ exactly for each server; the declaration is `kp = k` ($k \ge 128$). The test
`small_case_test` part (d) checks the distribution of $r$ exactly for $k = 2, \dots, 10$ through the same builder.

### 1B.5 Theorem 2: no padding (rules §5) and small-case tests

1. *Stored bits.* Every stored bit is read on some execution (server $j$ reads one block of every row, and over
   executions $q_j$ takes every value, so every block $3m + v$ is read; block $3T$ is read by a constant read). Every
   read wire is sent and feeds an AND gate with a decoder literal, so it is used. Block $3T$ stores exactly $R$ bits.
2. *Message bits.* Each answer bit determines the output on some execution (the one whose index selects it, with
   $r \ne 0$ for server-1 row bits); no answer bit equals another bit of the same message on every execution. The two
   query bits are not equal on every execution and both matter.
3. *Removable gates.* Every one-hot output $h[c]$ is used (each row has an AND for every $c < w$, $T \ge 1$). Replacing
   any selection AND by a constant, its input or its negation changes the output when $i$ selects that position (for
   a suitable database); every chain XOR merges disjoint, individually observable sets of terms; $\mathit{use}$ and the
   $t[m]$ gates are needed by §1B.4.1; the coin tree and `add3` gates are needed for exact $q_j$ values.
   `divmod_constant` and `build_mux_tree` are the reference circuits $D$ and $M$, verbatim (charged at exactly
   $D(n_0, 3w)$ and $M(J, 1)$). `tri_small_case_test()` runs the exact single-gate output-level ODC scan of rules §5
   (replacement by $0, 1, a, \neg a, b, \neg b$, plus absorbable-NOT detection) over all client outputs (both queries
   and the reconstructed bit) and **all** valid executions (every database, index and coin string) of 8 small cases,
   and finds nothing; only the reference divider is exempt (the multiplexer trees are scanned and clean). On the same
   executions `wire_identity_scan` checks the reviewer standard: no counted gate equals a constant or any existing
   non-descendant wire (or its negation); it finds nothing. All $D(n_0, 3w)$ divider gates feed a used output (the
   divider's remainder bits are the part wires, and every carry, comparison and remainder gate feeds the final
   remainder), and no other query gate has a constant input.
4. *Duplicate reads.* None: the read bases of the rows differ by multiples of 3 and offsets are $< 3$.
5. *Error-only subcircuits.* None: the only randomness is $r$, which makes the queries private.

**Small-case tests (rules §8 item 5).** Theorem 2 is stated for $w = 32768$; the builders take $\beta$ ($w = 2^\beta$)
as a parameter so the tests run the identical code at $\beta \le 5$, outside the theorem's range (allowed by rules
§8 item 5). `tri_small_case_test()` uses the same builders (`build_query_A`,
`build_client_A`, `build_onehot`, `build_coin_trit`, `add3`, and the verbatim reference `divmod_constant` and
`build_mux_tree`) that define the counts: (a) it compares $G_Q$, $G_R$ of Theorem 2 with the built circuits for 210
parameter sets ($\beta = 1..5$, $T \in \{1,2,3,5,8\}$, $R \in \{0, 1, w/2\}$, $k \in \{2,4,6\}$) and the built
divider with `D_ref`, and builds the listed points' query circuits at full size; (b) for
$(T, R, k, \beta) \in \{(1,0,2,1), (1,1,2,1), (2,0,2,1), (2,1,2,1), (1,1,4,1), (1,0,6,1), (1,1,2,2), (1,2,2,2)\}$ it
evaluates the built client circuit on every database $x \in \{0,1\}^{n_0}$, every index and every coin string, with
the answers computed directly from the stored structures of §1B.1, and checks the query wires against
$(a \mp r) \bmod 3$ and the output against $x_i$; (c) runs the ODC scan above; (d) checks the exact distribution of
$r$ for $k = 2..10$. The cases cover every branch used at the listed points (decoder base case and recursion, $R = 0$
and $R \ge 1$, multiplexer trees with $J = 1$, even and odd $J$, coin trees with one, two and three leaves, the divider
on restricted ranges).

## 5. Exact evaluation of the nominated direct sums at `n = 10^{10}` (rules §5.3)

**`4 × m14D7 + 1 × triKP_T97149_R12800_k128`.** Native data: `X` per server `['324665344', '470', '470', '15400960', '64113', '1485438976', '14', '15400960']` (`[S, R, B, U, G_A, G_P, C_q, C_a]`,
both servers equal), `G_Q,X = 631`, `G_R,X = 61,673,780`; `Y` server 1 `['9550148096', '97150', '97150', '3183391232', '0', '9550135296', '2', '3183391232']`, server 2 `['9550148096', '97150', '97150', '3183391232', '0', '0', '2', '3183391232']`,
`G_Q,Y = 607`, `G_R,Y = 12,733,889,610`. `S_X` is a multiple of `w`, so the `a` copies of `X` have no alignment gap, and the single copy of `Y` is last, so it occupies exactly `S_Y` bits (rules §5.3: `S = a·⌈S_X⌉_w + (b − 1)·⌈S_Y⌉_w + S_Y`).
- Per server: `S = 4·324,665,344 + 9,550,148,096 = 10,848,809,472`; `R = 4·470 + 97150 = 99030`;
  `G_A = 4·64113 + 0 = 256452`; `W = 32768·99030 + 256452 = 3,245,271,492`.
- `C = (14 + 2) + 4·15,400,960 + 3,183,391,232 = 3,244,995,088`.
- `P = S_1 + G_P,1 = 10,848,809,472 + 4·1,485,438,976 + 9,550,135,296 = 26,340,700,672` (server 1 has the larger `G_P`).
- `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, 4) + Sel(Y, 1) + 3`
  `= 631 + 607 + 205 + 27 + 69 + 246,695,129 + 12,733,889,610 + 3 = 12,980,586,281`, with
  `Sel(X, 4) = min(G_R,X + 2·M(4, C_a,X), 4·G_R,X + M(4, 1)) = 246,695,129` and `Sel(Y, 1) = G_R,Y` (one copy: `M(1, ·) = 0`).

## 6. Native points & nominations

`costs.py` declares `m14D7`, `triKP_T97149_R12800_k128` and nominates `4 × m14D7 + 1 × triKP_T97149_R12800_k128` at `n = 10^{10}`. `small_case_test()` runs the Theorem 1 tests of
the base submission unchanged and `tri_small_case_test()` (§1B.5) for Theorem 2.

## 7. Relation to published work; what is new

- Theorem 1 is the `fd-halfspace-even` finite-difference scheme (Henzinger–Ragavan style odd-degree finite differences with
  half-space storage) from the earlier submission on this track; it is reproduced verbatim with its code.
- Theorem 2 is the $K_3$ triangle pair-XOR two-server scheme (as in the earlier tri-xor submission), proved here as one
  native point of arbitrary size $n_0 = 3wT + 2R$ with a Klein–Paterson-style two-level selection: one shared one-hot
  decoder of the in-block offset serves every row of both answers ($G_R pprox 4n_0/3$ instead of $5n_0/3$), and the
  query uses a 6-gate mod-3 adder ($G_Q = D(n_0, 3w) + 4k + 7$).
- **New here:** the direct sums use one copy of a Theorem 2 point, so the rules' selection charge `Sel(Y, b)` is just
  `G_R,Y`; at equal (or lower) W, S, C, P this lowers L by 14–20% against the
  earlier direct-sum points listed in the corollaries.
