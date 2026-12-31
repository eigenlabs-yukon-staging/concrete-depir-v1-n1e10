# Complete `K_B^(3)` Block-Partitioned Degree-3 Woodruff–Yekhanin Two-Server PIR (`wy-kb3`)

## 0. Theorem and exact cost formulas

**Theorem.** For every pair of integers `B ≥ 6` and `t ≥ 1` (putting `L_blk = 2^t`, `H = C(B, 3)`, `m = B · L_blk`,
`n_0 = H · L_blk^3`, and block size `w = 32,768`), there is a two-server information-theoretic PIR scheme (`wy-kb3`)
for databases of `n_0` bits over the complete 3-uniform hypergraph `K_B^(3)` with:
- **Perfect correctness** (`ε_c = 0`, `kc = p`) and **perfect one-server privacy** (`ε_p = 0`, `kp = p`),
- **Identical per-server quantities** (`j ∈ {1, 2}`):
  - `S_j = n_0`, `R_j = B_j = ⌈n_0 / w⌉`, `U_j = n_0`,
  - `G_A,j = 4 · n_0 + 4 · C(B − 1, 2) · L_blk^2 − m`,
  - `G_P,j = 0`, `C_q,j = m`, `C_a,j = m`,
- **Client gate counts:**
  - `G_Q = U(B, 3) + (4·B − 9)·t + B · GDec(t) + m`, where `U(B, 3)` is the exact procedure-defined gate count of
    `build_unrank_state(B, 3)` in `costs.py` (with `U(17, 3) = 406`, `U(32, 3) = 1,081`, `U(63, 3) = 2,763`),
    `Dec_pow2(1) = 0`, `Dec_pow2(k) = Dec_pow2(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k` (`k ≥ 2`), and
    `GDec(1) = 2`, `GDec(k) = GDec(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k` (`k ≥ 2`),
  - `G_R = 3·m − 1`.

**Headline point at `n = 10^{10}` bits (`k32t7`, `B = 32, t = 7, L_blk = 128, H = 4,960, m = 4,096`, `pad`):**
`n_0 = 10,401,873,920 ≥ 10^{10}`, yielding:
- **`W = 52,039,839,744`** (`R = B = 317,440`, `G_A = 41,637,965,824`),
- **`S = 10,401,873,920`** (`1.0402n ≤ 1.1n`),
- **`C = 8,192`** (`C_q = C_a = 4,096`),
- **`L = 23,609`** (`G_Q = 11,322`, `G_R = 12,287`),
- **`P = 10,401,873,920`** (`G_P = 0`),
- **`C · L = 193,404,928`**.

## 1. Construction

### 1.1 Block-partitioned `K_B^(3)` database indexing

Let `T_0, T_1, …, T_{H−1}` be all `H = C(B, 3)` 3-subsets `T_s = (b_1(s) < b_2(s) < b_3(s))` of `{0, …, B − 1}` in
colexicographic order (increasing by `(b_3, b_2, b_1)`). Partition `m = B · L_blk` formal variables into `B`
disjoint blocks of `L_blk = 2^t` variables: `y[p, x_p]` for `p ∈ [B]`, `x_p ∈ [L_blk]` (flat position `q = p·L_blk + x_p`).

Index a database `x ∈ {0, 1}^{n_0}` (`n_0 = H · L_blk^3`) by `i ∈ [n_0]` via binary bit-slicing with zero arithmetic:

    i = x_1 + L_blk · (x_2 + L_blk · (x_3 + L_blk · s)),   x_1, x_2, x_3 ∈ [L_blk],  s ∈ [H].

The target bit `x[i]` corresponds to the degree-3 monomial `y[b_1(s), x_1] · y[b_2(s), x_2] · y[b_3(s), x_3]`, whose
support is the weight-3 indicator `v(i) ∈ {0, 1}^m` equal to `1` at the three distinct positions
`q_1 = b_1(s)·L_blk + x_1`, `q_2 = b_2(s)·L_blk + x_2`, `q_3 = b_3(s)·L_blk + x_3` (`b_1 < b_2 < b_3`).

### 1.2 Protocol over `F_2`

Define the homogeneous degree-3 multilinear polynomial over `F_2`:

    F(y) = ⊕_{s=0}^{H−1} ⊕_{x_1, x_2, x_3 ∈ [L_blk]} x[s, x_1, x_2, x_3] · y[b_1(s), x_1] · y[b_2(s), x_2] · y[b_3(s), x_3].

Its `m` first-order partial derivatives are `D[q](y) = ∂F/∂y_q(y)` for `q ∈ [m]`:

- **Preprocess (`Preprocess_1, Preprocess_2`):** Both servers store the raw database `x` verbatim (`S_j = n_0`,
  `G_P,j = 0`) packed into `R_j = ⌈n_0 / w⌉` 4 KiB blocks.
- **Query (`Query(i; u)`):** On target index `i = (x_1, x_2, x_3, s)` and uniform mask `u ∈ {0, 1}^m`, the client
  computes the weight-3 indicator `oh = v(i) ∈ {0, 1}^m`, sends `q_1 = u` to server 1 (free wiring) and
  `q_2 = u ⊕ oh` to server 2 (`C_q,j = m`), and keeps `oh` as local state.
- **Answer (`Answer_j(q_j)`):** Server `j` reads all `R_j = ⌈n_0 / w⌉` blocks sequentially (`B_j = R_j`, `U_j = n_0`,
  zero address gates) and returns the `m`-bit gradient vector `a_j = (D[0](q_j), …, D[m − 1](q_j))` (`C_a,j = m`).
- **Reconstruct (`Reconstruct(oh, a_1, a_2)`):** Output `out = ⊕_{q=0}^{m−1} (oh[q] ∧ (a_1[q] ⊕ a_2[q]))`.

## 2. Correctness (`ε_c = 0`)

For any `i = (x_1, x_2, x_3, s)` with target triple `Q = {q_1, q_2, q_3}` (`q_r = b_r(s)·L_blk + x_r`, pairwise
distinct since `b_1 < b_2 < b_3`), we have `q_2 = q_1 ⊕ 1_Q`. Since `F` is a sum of degree-3 multilinear monomials
`M_e(y) = y_{e_1} y_{e_2} y_{e_3}` over distinct triples `e = {e_1, e_2, e_3}`:

    out = ⊕_{q ∈ Q} (D[q](u) ⊕ D[q](u ⊕ 1_Q)) = ⊕_e x[e] · Φ_e(u),

where `Φ_e(u) = ⊕_{q ∈ Q ∩ e} (∂M_e/∂y_q(u) ⊕ ∂M_e/∂y_q(u ⊕ 1_Q))` depends only on `|Q ∩ e| ∈ {0, 1, 2, 3}`:
- `|Q ∩ e| = 0`: the sum is empty, so `Φ_e(u) = 0`.
- `|Q ∩ e| = 1`, say `Q ∩ e = {q_a}` and `e = {q_a, r_1, r_2}` with `r_1, r_2 ∉ Q`: `∂M_e/∂y_{q_a}(y) = y_{r_1} y_{r_2}`
  does not depend on coordinates in `Q`, so `u_{r_1} u_{r_2} ⊕ u_{r_1} u_{r_2} = 0`.
- `|Q ∩ e| = 2`, say `Q ∩ e = {q_a, q_b}` and `e = {q_a, q_b, r}` with `r ∉ Q`:
  `∂M_e/∂y_{q_a}(u) ⊕ ∂M_e/∂y_{q_a}(u ⊕ 1_Q) = u_{q_b} u_r ⊕ (u_{q_b} ⊕ 1) u_r = u_r`, and by symmetry the `q_b` term
  is also `u_r`, so `Φ_e(u) = u_r ⊕ u_r = 0`.
- `|Q ∩ e| = 3` (unique monomial `e = Q`): for each `{a, b, c} = {1, 2, 3}`,
  `u_{q_b} u_{q_c} ⊕ (u_{q_b} ⊕ 1)(u_{q_c} ⊕ 1) = u_{q_b} ⊕ u_{q_c} ⊕ 1`. Summing over the three choices of `a ∈ {1, 2, 3}`
  gives `(u_{q_2} ⊕ u_{q_3} ⊕ 1) ⊕ (u_{q_1} ⊕ u_{q_3} ⊕ 1) ⊕ (u_{q_1} ⊕ u_{q_2} ⊕ 1) = 1` over `F_2` identically!

Therefore `out = x[i]` for every database `x ∈ {0, 1}^{n_0}`, every index `i ∈ [n_0]`, and every coin string `u ∈ {0, 1}^m`.

## 3. Privacy (`ε_p = 0`)

For every index `i ∈ [n_0]`, `q_1 = u` is uniform on `{0, 1}^m`, and since `u ↦ u ⊕ v(i)` is a bijection on
`{0, 1}^m`, `q_2 = u ⊕ v(i)` is also uniform on `{0, 1}^m`. Thus each server's single-query distribution is
independent of `i` (`ε_p = 0`, `kp = p`).

## 4. Exact circuit constructions, gate counts, and §5 kind-3 irredundancy

All circuits use only 2-input Boolean gates (`rules.md` §3, `B_2` basis) with **zero standalone NOT gates** (`0` NOT
gates in `Preprocess`, `Query`, `Answer`, and `Reconstruct`).

### 4.1 Preprocess: `G_P,j = 0`, `S_j = n_0`

Both servers store `x` directly without transformation (`G_P,1 = G_P,2 = 0`, `S_1 = S_2 = n_0`).

### 4.2 Query: `G_Q = U(B, 3) + (4·B − 9)·t + B · GDec(t) + m`

`build_query(B, t)` receives the `3t + ⌈log₂ H⌉` index wires `(x_1, x_2, x_3, s)` (LSB first) and `m` uniform coin
wires `u`, and consists of four stages:

#### Stage 1: Uniform structural colex unranking `build_unrank_state(B, 3)` (`U(B, 3)` gates, `0` extra control gates)

`build_unrank_state(c, s_wires, B, 3)` runs the uniform structural colex unranking circuit for `k = 3` elements out
of `B ≥ 6` (identical to the accepted `e6afb18a` / `a5ee8bdc` unranking engine), maintaining physical state flags
`τ_t` (`t ∈ T ⊆ {1, 2, 3}`; initially `τ_3 = 1`, `τ_0` emits no gate) and a residual bus `s` (initially `s_0`, width
`⌈log₂ C(B, 3)⌉`), using signed literals `(wire, polarity)` so all internal negations are absorbed into 2-input gate
tables. At compile time, for every reachable true remaining count `t* ∈ {0, 1, 2, 3}` it tracks:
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
3. **Rule 5 (sound guard omission) & Rule 5b (small-`p` stay folding):** omit the state guard `τ_t` (`ι_t = c_{w_t}`)
   iff for every other reachable true state `t' ∈ dom(I) \ {t}` (including `t' = 0` when present), either:
   - *(a) interval exclusion:* under `only_msb_ge`, `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}`; otherwise
     `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < c` (computed exactly by `_max_masked_on_interval`), OR
   - *(b) `t = 1` dominance:* `t = 1`, `t' ≥ 1`, and either `C(p, t') = 0` or (`C(p, t') ≤ c` and `w_{t'} ≥ w_1`).
   Set `active_lits[p] = ∨_{t ∈ T} ι_t` and update `τ'_t = (τ_t ∧ ¬ι_t) ∨ ι_{t+1}` for each active `t ≥ 1` (with the
   small-`p` `p ≤ 4` Rule-5b stay-folding when `0 ∉ dom(I)`, where `t = 1` cannot be reached from `t* = 0` so
   `stay_1 = ¬ι_1` when `p = 1` or when `t = 1` is the sole remaining stay state). Note: for `k = 3`, for every
   `B ≥ 8` the rank `C(B, 3) − 1` selects `{B − 3, B − 2, B − 1} ⊆ {5, …, B − 1}`, so `t* = 0` is already reachable
   before `p = 4` (`0 ∈ dom(I)` at all `p ≤ 4`); for `B ∈ {6, 7}`, `check_unrank_invariant(B, 3)` exhaustively verifies
   Rule 5b as well.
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

**Whole-range proof of simulation invariants (I1)–(I3) for all `B ≥ 6` (`k = 3`).**
For any valid rank `s_0 ∈ [0, C(B, 3))`, let `T_{s_0} = {b_1 < b_2 < b_3}` be the `s_0`-th 3-subset in colex order,
and at the start of step `p` let `t* = |T_{s_0} ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(b_u, u) ∈ [0, C(p + 1, t*))` be
the exact combinatorial residual. By downward induction on `p = B − 1, …, 0`:
- **(I1)** `τ_t = [t* = t]` for every `t ∈ T`.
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
    so `ι_1` never turns `active_lits[p]` from `0` to `1` falsely; `t = 1` never modifies `s` (Rule 1); and for all
    `B ≥ 8` we have `0 ∈ dom(I)` at all `p ≤ 4`, so `stay_1 = τ_1 ∧ ¬ι_1 = 0` identically (and for `B ∈ {6, 7}`,
    `check_unrank_invariant` exhaustively verifies Rule 5b).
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

**Key innovation — zero-gate slot-control reuse:** By invariant (I1), at step `p` (`p = B − 1` down to `0`),
`T_pre[p] = (τ_2, τ_3)` holds the exact remaining-weight indicators `([t* = 2], [t* = 3])` before deciding block `p`.
Whenever `active_lits[p] = 1` (`p ∈ {b_1, b_2, b_3}`):
- `p = b_3` iff `t* = 3` (`τ_3 = 1, τ_2 = 0`),
- `p = b_2` iff `t* = 2` (`τ_2 = 1, τ_3 = 0`),
- `p = b_1` iff `t* = 1` (`τ_2 = 0, τ_3 = 0`).
Moreover, for every `B ≥ 6`:
- For `1 ≤ p ≤ B − 3`, `τ_2` is non-constant (equals `1` on `{0, 1, B − 1}` and `0` on `{B − 3, B − 2, B − 1}`),
  and is already used inside `build_unrank_state` to compute `active_lits[p]`.
- For `2 ≤ p ≤ B − 2`, `τ_3` is non-constant (equals `1` on `{0, 1, 2}` and `0` on `{0, 1, B − 1}`), and is already
  used inside `build_unrank_state` to compute `active_lits[p]`.
Thus exposing `T_pre` adds **exactly `0` gates** beyond `U(B, 3)` (`c.size(all_roots) == c.size(active_roots)`),
completely eliminating the `2,522`-gate dedicated block selector of `wy-block-3`!

#### Stage 2: Per-block offset routing (`(4·B − 9)·t` gates)

Compute the three `t`-bit pairwise differences `d12 = x_1 ⊕ x_2`, `d13 = x_1 ⊕ x_3`, `d23 = x_2 ⊕ x_3` (`3t` XOR gates).
For each block `p ∈ [B]`, select the `t`-bit local offset `coord[p]` active when `active_lits[p] = 1`:
- `p = 0`: can only be `b_1`, so `coord[0] = x_1` (`0` gates).
- `p = 1`: can be `b_1` or `b_2`, so `coord[1] = x_1 ⊕ (τ_2^{(1)} ∧ d12)` (`2t` gates).
- `2 ≤ p ≤ B − 3` (`B − 4` blocks): can be `b_1, b_2`, or `b_3`, so
  `coord[p] = (x_1 ⊕ (τ_2^{(p)} ∧ d12)) ⊕ (τ_3^{(p)} ∧ d13)` (`4t` gates each; since `τ_2^{(p)} ∧ τ_3^{(p)} = 0` on
  all valid ranks, this evaluates to `x_1`, `x_2`, or `x_3` on `t* = 1, 2, 3`).
- `p = B − 2`: can only be `b_2` or `b_3`, so `coord[B − 2] = x_2 ⊕ (τ_3^{(B−2)} ∧ d23)` (`2t` gates).
- `p = B − 1`: can only be `b_3`, so `coord[B − 1] = x_3` (`0` gates).
Total Stage 2 gates: `3t + 2t + (B − 4)·4t + 2t = (4B − 9)·t` (all signed-literal `_and_lit` / `_xor_lit` absorb any
polarity of `τ_2, τ_3` with `0` NOT gates).

#### Stage 3: Recursive gated power-of-two decoders (`B · GDec(t)` gates)

For each block `p ∈ [B]`, `build_gated_onehot_pow2_lits(c, coord[p], active_lits[p])` outputs the `2^t` indicator
wires `oh[p, j] = active_lits[p] ∧ [coord[p] = j]` (`j ∈ [2^t]`):
- Base `t = 1`: `[en ∧ ¬coord_0, en ∧ coord_0]` (`GDec(1) = 2` gates, absorbing polarity of `en` and `¬coord_0`).
- Recursion `t ≥ 2`: split `k_L = ⌊t/2⌋`, `k_R = t − k_L`; compute `low_g = build_gated_onehot_pow2_lits(coord[:k_L], en)`
  (`GDec(k_L)` gates) and `high = build_onehot_pow2_lits(coord[k_L:])` (`Dec_pow2(k_R)` gates, with `Dec_pow2(1) = 0`,
  `Dec_pow2(k) = Dec_pow2(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k`), and form all `2^t` outer-product ANDs
  `high[h] ∧ low_g[l]` (`2^t` gates).
This yields the exact recurrence `GDec(1) = 2`, `GDec(t) = GDec(⌊t/2⌋) + Dec_pow2(⌈t/2⌉) + 2^t` (giving `GDec(1..8) =
2, 6, 14, 26, 50, 90, 166, 306`), strictly saving gates over flat gating for every `t ≥ 4` (e.g., `166` vs `172` at
`t = 7`, saving `32 · 6 = 192` gates at `B = 32, t = 7`), with `0` standalone NOT gates.

#### Stage 4: Masking (`m` gates)

Form `q_2[q] = u[q] ⊕ oh[q]` (`m` XOR gates). Summing Stages 1–4 gives:

    G_Q = U(B, 3) + (4·B − 9)·t + B · GDec(t) + m.

**§5 kind-3 irredundancy of `Query`:**
- `build_unrank_state(B, 3)`: `costs.small_case_test()` exhaustively verifies BOTH exact colex-membership outputs
  (`member_lits` and `T_pre` vs `colex_subsets(B, 3)`) AND simulation invariants `(I1)–(I3)` via
  `check_unrank_invariant(B, 3)` on ALL `B ∈ {6, 7, 8, 9, 10, 12, 15, 16}` AND headline `B = 32` (`4,960` ranks),
  covering 100% of construction branches (including `iv_hull_collapse` and `block_hull_collapse`, `branches_covered = True`),
  plus zero restricted ODCs (`{0, 1, a, ~a, b, ~b}` and absorbable NOTs) on `Query_ind(B, t)` for
  `(B, t) ∈ {(6, 1), (7, 1), (8, 1), (8, 2), (9, 1), (10, 1)}` and on headline `build_unrank_state(32, 3)`.
- Stages 2–4: `costs.small_case_test()` exhaustively verifies **zero global non-descendant existing-wire replacements**
  on every non-unrank gate in `Query_ind(B, t)` for `(B, t) ∈ {(6, 1), (7, 1), (8, 1), (8, 2), (9, 1), (10, 1)}` AND
  on `GDec(t)` for every `t ∈ {1, 2, 3, 4, 5, 6, 7, 8}` (including headline `t = 7`). For Stage 4, each `q_2[q]`
  depends on the fresh independent uniform coin `u[q]` that enters no other gate.

### 4.3 Answer: `G_A,j = 4·n_0 + 4 · C(B − 1, 2) · L_blk^2 − m`

Server `j` reads all `R_j = ⌈n_0 / w⌉` blocks at fixed constant addresses `0, 1, …, R_j − 1` (`0` address gates,
`B_j = R_j`, `U_j = n_0`) and factors the `m` partial derivatives `D_j[p, x_p]` into three stages (`build_answer` in
`costs.py`), using `P_+ = {(b_1, b_2) : 0 ≤ b_1 < b_2 ≤ B − 2}` (`|P_+| = C(B − 1, 2)`) and
`P_- = {(b_2, b_3) : 1 ≤ b_2 < b_3 ≤ B − 1}` (`|P_-| = C(B − 1, 2)`):

1. **Leading-pair plane contractions `U[b_1, b_2, x_1, x_2]`** for each `(b_1, b_2) ∈ P_+` and `(x_1, x_2) ∈ [L_blk]^2`:
   `U[b_1, b_2, x_1, x_2] = ⊕_{b_3 = b_2 + 1}^{B − 1} ⊕_{x_3 ∈ [L_blk]} (x[b_1, b_2, b_3, x_1, x_2, x_3] ∧ u[b_3, x_3])`.
   There are `(B − 1 − b_2) · L_blk ≥ L_blk ≥ 2` products summed per `(b_1, b_2, x_1, x_2)`, taking
   `2·(B − 1 − b_2)·L_blk − 1` gates. Since `Σ_{0 ≤ b_1 < b_2 ≤ B − 2} (B − 1 − b_2) = C(B, 3) = H`, Stage 1 uses:
   `2·H·L_blk^3 − C(B − 1, 2)·L_blk^2 = 2·n_0 − C(B − 1, 2)·L_blk^2` gates.
2. **Trailing-pair plane contractions `V[b_2, b_3, x_2, x_3]`** for each `(b_2, b_3) ∈ P_-` and `(x_2, x_3) ∈ [L_blk]^2`:
   `V[b_2, b_3, x_2, x_3] = ⊕_{b_1 = 0}^{b_2 − 1} ⊕_{x_1 ∈ [L_blk]} (x[b_1, b_2, b_3, x_1, x_2, x_3] ∧ u[b_1, x_1])`.
   There are `b_2 · L_blk ≥ L_blk ≥ 2` products summed per `(b_2, b_3, x_2, x_3)`, and `Σ_{1 ≤ b_2 < b_3 ≤ B − 1} b_2 = C(B, 3) = H`,
   so Stage 2 uses `2·n_0 − C(B − 1, 2)·L_blk^2` gates.
3. **Final derivative sums `D_j[p, x_p]`** for every `p ∈ [B]`, `x_p ∈ [L_blk]`:
   each `D_j[p, x_p]` sums:
   - `U[p, b_2, x_p, x_2] ∧ u[b_2, x_2]` over `b_2 ∈ {p + 1, …, B − 2}` and `x_2 ∈ [L_blk]` (`p` smallest),
   - `U[b_1, p, x_1, x_p] ∧ u[b_1, x_1]` over `b_1 ∈ {0, …, p − 1}` (when `p ≤ B − 2`) and `x_1 ∈ [L_blk]` (`p` middle),
   - `V[b_2, p, x_2, x_p] ∧ u[b_2, x_2]` over `b_2 ∈ {1, …, p − 1}` and `x_2 ∈ [L_blk]` (`p` largest).
   Every triple in `K_B^(3)` containing `p` is counted exactly once, and every `p ∈ [B]` has `C(B − 1, 2) ≥ 10`
   incident triples, so every `D_j[p, x_p]` sums at least `(B − 2)·L_blk ≥ 8` terms. Across all `p ∈ [B]`, the three
   families contribute `C(B − 1, 2) + C(B − 1, 2) + C(B − 1, 2) = 3·C(B − 1, 2)` pair-entries of width `L_blk` per
   `x_p ∈ [L_blk]`, costing `2·3·C(B − 1, 2)·L_blk^2 − B·L_blk = 6·C(B − 1, 2)·L_blk^2 − m` gates.

Summing Stages 1–3:

    G_A,j = (2·n_0 − C(B − 1, 2)·L_blk^2) + (2·n_0 − C(B − 1, 2)·L_blk^2) + (6·C(B − 1, 2)·L_blk^2 − m)
          = 4·n_0 + 4 · C(B − 1, 2) · L_blk^2 − m.

Every Stage-1 product `x[b_1, b_2, b_3, x_1, x_2, x_3] ∧ u[b_3, x_3]` and Stage-2 product
`x[b_1, b_2, b_3, x_1, x_2, x_3] ∧ u[b_1, x_1]` involves a distinct pair `(x_e, u_q)` (since `b_1 < b_3`), every
prefix XOR sum in Stages 1–2 has a unique non-empty multilinear polynomial support over `(x, u)`, and every Stage-3
AND/XOR gate computes a unique degree-3 multilinear polynomial over `(x, u)` observable at `D_j[p, x_p]` by setting
a single query bit `u[b, x'] = 1`. Thus no gate merges, folds, or is replaceable by any constant or non-descendant wire.

*Small-case hand check (`B = 6, t = 1`, `L_blk = 2, H = 20, m = 12, n_0 = 160`):*
`G_A,j = 4(160) + 4·C(5, 2)·4 − 12 = 640 + 160 − 12 = 788`, matching `build_answer` in `costs.small_case_test()`
exactly (`788`, and `5,736` at `B = 6, t = 2`).

### 4.4 Reconstruct: `G_R = 3·m − 1 = 3·B·2^t − 1`

`build_reconstruct` computes `d[q] = a_1[q] ⊕ a_2[q]` (`m` XOR gates), `p[q] = oh[q] ∧ d[q]` (`m` AND gates), and
`acc[q] = acc[q − 1] ⊕ p[q]` (`m − 1` XOR gates, `acc[0] = p[0]`), totaling `G_R = 3·m − 1` gates (`0` NOT gates).

**Global honest-execution non-descendant wire-replacement proof (`rules.md` §5 kind 3) for all `B ≥ 6, t ≥ 1` (`L_blk = 2^t ≥ 2`):**
Every wire in `Reconstruct` is one of `oh[r], a_1[r], a_2[r], d[r], p[r]` (`0 ≤ r < m`) or `acc[r]` (`1 ≤ r < m`).
For any gate `g ∈ {d[q], p[q], acc[q]}`:
1. **Elimination of `0, 1`, all `oh[r], ¬oh[r]`, and all negated non-`oh` wires (`¬a_1[r], ¬a_2[r], ¬d[r], ¬p[r], ¬acc[r]`):**
   For any query `(tr, x_1, x_2, x_3)` (with `oh[q] = 1` when `g = d[q]`, so `g` is observable at `out` on every
   witness below), setting `x = 0` gives `a_1[r] = a_2[r] = d[r] = p[r] = acc[r] = 0` for all `r`, so `g = 0` while
   `1` and every negated non-`oh` wire equal `1`. Meanwhile each gate `g` takes value `1` on an explicit observable
   honest execution below, ruling out `0` as well. For any `oh[r]` (or `¬oh[r]`): on `x = 0`, `g = 0` identically as
   `i` varies across queries realizing `oh[r] = 1` (and when `g = d[q]` and `r` lies in the same block as `q`, `oh[r]`
   is constant `0` on `oh[q] = 1`, already ruled out).
2. **Gate `d[q] = a_1[q] ⊕ a_2[q]` (observable whenever `oh[q] = 1`; let `q = p_q·L_blk + x_q`):**
   - *Against `a_1[r]` and `a_2[r]` (all `r ∈ [m]`):* Query any triple `tr` containing `q` (`Q = {q_1, q_2, q_3} ∋ q`,
     `oh[q] = 1`) with `x = e_{(tr, x_{tgt})}`. Taking `u = 0` gives `a_1[r] = 0 ∀r` and `d[q] = 1`; taking `u = 1_Q`
     gives `a_2[r] = 0 ∀r` and `d[q] = 1`.
   - *Against `d[r], p[r]` (`r ≠ q`):* Since `B ≥ 6`, pick a triple `tr` containing `p_q` (with offset `x_q`) and
     omitting `r` (if `r` is in another block `p_r ≠ p_q`, choose the other two blocks from `[B] \ {p_q, p_r}`, size
     `≥ 4`; if `r` is in block `p_q`, `x_r ≠ x_q` so any triple with offset `x_q` omits `r`). With `u = 0` and
     `x = e_{(tr, x_{tgt})}`, `oh[q] = 1`, `d[q] = 1`, and `d[r] = p[r] = 0`.
   - *Against `acc[r]` (`r < q`, non-descendant of `d[q]`):* Choose `tr = (b_1, b_2, b_3)` containing `q` (`Q = {q_1 < q_2 < q_3}`).
     If `p_q ≤ B − 3`, put `p_q = b_1` (`q = q_1`); on `u = 0, x = e_{(tr, x_{tgt})}`, `oh[j] = 0 ∀j < q`, so
     `acc[r] = 0 ≠ 1 = d[q]`. If `p_q ≥ B − 2` (`q = q_3`, `b_1 = 0, b_2 = 1`): if `r < q_1` or `q_2 ≤ r < q`, then
     `u = 0, x = e_{(tr, x_{tgt})}` has `acc[r] = 0 ≠ 1 = d[q]`; if `q_1 ≤ r < q_2`, pick a 4th block `b' ∉ {b_1, b_2, p_q}`
     (`B ≥ 6`), keep query `(tr, 0, 0, x_q)` (`oh[q] = 1`), and set `u = e_{(b', 0)}` and `x = e_{(b_1, b_2, b', 0, 0, 0)}`:
     then `D[q] = 0` on both servers (`d[q] = 0`), while `p[q_1] = 1` and `p[j] = 0` for all `j ∈ (q_1, q_2)`, giving
     `acc[r] = 1 ≠ 0 = d[q]`.
3. **Gate `p[q] = oh[q] ∧ d[q]` (always observable at `out`):**
   - *Against `a_1[r], a_2[r], d[r], p[r]` (`r ≠ q`) and `acc[r]` (`r < q`):* Every witness in item 2 has `oh[q] = 1`,
     so `p[q] = d[q]` on every witness and separates `p[q]` identically from all of them.
   - *Against `a_1[q], a_2[q], d[q]`:* Fix `tr` containing `q` (`x = e_{(tr, x_{tgt})}`), but query offset `x_q ⊕ 1 ≠ x_q`
     in block `p_q` (valid since `L_blk ≥ 2`), so `oh[q] = 0` and `p[q] = 0`. Taking `u = 0` gives `a_2[q] = d[q] = 1 ≠ 0 = p[q]`;
     taking `u = 1_{Q'}` (where `Q'` is the queried triple) gives `a_1[q] = d[q] = 1 ≠ 0 = p[q]`.
4. **Accumulator gate `acc[q] = acc[q − 1] ⊕ p[q]` (`1 ≤ q ≤ m − 1`, always observable at `out`):**
   - *Against `a_1[r], a_2[r]` (all `r ∈ [m]`):* Take `tr = (0, 1, 2)` at `(0, 0, 0)` if `q ≥ 2·L_blk` (`q_3 = 2·L_blk ≤ q`),
     or `tr = (0, 2, 3)` at `(0, 0, 0)` if `1 ≤ q < 2·L_blk` (`q_1 = 0 ≤ q < 2·L_blk = q_2`). On `x = e_{tgt}`,
     both `u = 0` (`a_1[r] = 0 ∀r`) and `u = 1_Q` (`a_2[r] = 0 ∀r`) give `acc[q] = 1`.
   - *Against `d[r], p[r]` (all `r ∈ [m]`):* We pick a triple `tr` omitting `r` whose target positions `q_1 < q_2 < q_3`
     have odd parity in `[0, q]` (so `u = 0, x = e_{tgt}` gives `acc[q] = 1` and `d[r] = p[r] = 0`):
     - If `r = 0`: for `1 ≤ q < L_blk`, take `(0, 1, 2)` at `(1, 0, 0)` (`q_1 = 1 ≤ q < L_blk = q_2`, omitting `r = 0`);
       for `L_blk ≤ q < 3·L_blk`, take `(1, 3, 4)` at `(0, 0, 0)` (`q_1 = L_blk ≤ q < 3·L_blk = q_2`);
       for `q ≥ 3·L_blk`, take `(1, 2, 3)` at `(0, 0, 0)` (`q_3 = 3·L_blk ≤ q`).
     - If `r ≥ 1` and `p_r ≥ 3`: for `q ≥ 2·L_blk`, take `(0, 1, 2)` at `(0, 0, 0)` (`q_3 = 2·L_blk ≤ q`, omitting `r ≥ 3·L_blk`);
       for `1 ≤ q < 2·L_blk`, take `(0, 2, b_3)` with `b_3 ∈ {3, 4} \ {p_r}` at `(0, 0, 0)` (`q_1 = 0 ≤ q < 2·L_blk = q_2`).
     - If `r ≥ 1` and `p_r ≤ 2`: for `1 ≤ q < 3·L_blk`, take `(0, 3, 4)` at `(0, 0, 0)` (`q_1 = 0 ≤ q < 3·L_blk = q_2`,
       omitting `r` since `r ≥ 1` implies either `p_r = 0, x_r ≥ 1 ≠ 0` or `p_r ∈ {1, 2}`);
       for `3·L_blk ≤ q < 4·L_blk` or `q ≥ 5·L_blk`, take `(3, 4, 5)` at `(0, 0, 0)` (`q_1 = 3·L_blk, q_2 = 4·L_blk, q_3 = 5·L_blk`);
       for `q = 4·L_blk`, take `(3, 4, 5)` at `(0, 1, 0)` (`q_1 = 3·L_blk ≤ q < 4·L_blk + 1 = q_2`, valid since `L_blk ≥ 2`);
       for `4·L_blk < q < 5·L_blk`, pick `b_1 < b_2` in `{0, 1, 2, 3} \ {p_r}` (size `3`) and take `(b_1, b_2, 4)` at
       `(0, 0, 0)` (`q_3 = 4·L_blk < q`, all three elements `< q`, omitting `r`).
   - *Against `acc[r]` (`r < q`, non-descendant of `acc[q]`):* Set `u = 0, x = e_{tgt}`:
     - If `p_q ≤ B − 3`: take `tr = (p_q, B − 2, B − 1)` at `(x_q, 0, 0)` ⇒ `q_1 = q > r`, so `acc[r] = 0 ≠ 1 = acc[q]`.
     - If `p_q ≥ B − 2` (so `p_q ≥ 4`): if `r ≥ 2·L_blk`, take `tr = (0, 1, p_q)` at `(0, 0, x_q)` (`q_1 = 0, q_2 = L_blk ≤ r < q = q_3`,
       so `acc[r] = 1 ⊕ 1 = 0 ≠ 1 = acc[q]`); if `r < 2·L_blk`, take `tr = (2, 3, p_q)` at `(0, 0, x_q)` (`r < 2·L_blk = q_1 < q_2 < q_3 = q`,
       so `acc[r] = 0 ≠ 1 = acc[q]`).

In `costs.small_case_test()`, `verify_reconstruct_honest_witnesses(B, t)` executes this exact honest-execution witness
corpus and mechanically verifies global non-descendant wire-replacement irredundancy for **every single one of the
`3·m − 1` gates** of `Reconstruct` against every constant and every non-descendant wire (both polarities) on `K_6^(3)`
at `t = 1` (`35` gates) and `t = 2` (`71` gates).

## 5. Exact evaluation of headline point `k32t7` at `n = 10^{10}` (`pad`, `rules.md` §5.1)

Set `B = 32, t = 7` (`L_blk = 2^7 = 128`, `H = C(32, 3) = 4,960`, `C(31, 2) = 465`, `m = 32 · 128 = 4,096`):
- `n_0 = 4,960 · 128^3 = 4,960 · 2,097,152 = 10,401,873,920 ≥ 10^{10}` (`pad` applies directly with `0` conversion overhead).
- `S = P = n_0 = 10,401,873,920` (`5·10^9 ≤ S ≤ 10^{14}`, `S = 1.0402n ≤ 1.1n`).
- `R = B_blk = ⌈10,401,873,920 / 32,768⌉ = 317,440` (exact multiple: `32,768 · 317,440 = 10,401,873,920`).
- `G_A = 4(10,401,873,920) + 4(465)(16,384) − 4,096 = 41,607,495,680 + 30,474,240 − 4,096 = 41,637,965,824`.
- `W = 32,768 · 317,440 + 41,637,965,824 = 10,401,873,920 + 41,637,965,824 = 52,039,839,744`.
- `C = 4,096 + 4,096 = 8,192`.
- `Dec_pow2(4) = Dec_pow2(2) + Dec_pow2(2) + 16 = 4 + 4 + 16 = 24`;
  `GDec(3) = GDec(1) + Dec_pow2(2) + 8 = 2 + 4 + 8 = 14`;
  `GDec(7) = GDec(3) + Dec_pow2(4) + 128 = 14 + 24 + 128 = 166`.
- `U(32, 3) = 1,081`; `(4·32 − 9)·7 = 119 · 7 = 833`; `32 · 166 = 5,312`.
- `G_Q = 1,081 + 833 + 5,312 + 4,096 = 11,322`.
- `G_R = 3 · 4,096 − 1 = 12,287`.
- `L = 11,322 + 12,287 = 23,609`.
- `C · L = 8,192 · 23,609 = 193,404,928`.

## 6. Native points

`costs.py` declares three native points covering `n = 10^{10}`: `k17t8` (`B = 17, t = 8`), `k32t7` (`B = 32, t = 7`,
headline), and `k63t6` (`B = 63, t = 6`), with no direct sums nominated.

## 7. Relation to published work

- **Source.** Builds on the degree-3 partial-derivative Woodruff–Yekhanin PIR protocol (CCC 2005 / SIAM J. Comput.
  2007), our accepted block-partitioned `wy-block-3` scheme (`a4b67911`), and the uniform structural colex unranking
  circuit `build_unrank` from our accepted `fd-halfspace-4KiB` (`e6afb18a`) / `fd-xorfirst-4KiB` (`a5ee8bdc`).
- **What is new here.** Replacing the fixed `H_{17, 597}` flat one-hot block selector (`2,522` gates) with
  `build_unrank_state(B, 3)` on the complete hypergraph `K_B^(3)` and directly reusing its internal remaining-weight
  state literals `(τ_2, τ_3)` as per-block slot-selection controls (at `0` extra selector gates and `0` NOT gates),
  combined with recursive gated decoders `GDec(t)`, scales cleanly to `B = 32, t = 7` (`m = 4,096`). At `n = 10^{10}`,
  this improves simultaneously on `C` (`8,192`, `−5.88%` vs `a4b67911`'s `8,704`), `L` (`23,609`, `−8.64%` vs `25,841`),
  and **`C · L` (`193,404,928`, `−14.01%` vs `224,920,064`)** with perfect correctness and perfect privacy.
