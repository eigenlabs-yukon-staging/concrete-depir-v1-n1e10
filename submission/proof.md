# 2D-Tiled Complete `K_B^(3)` Woodruff–Yekhanin Two-Server PIR (`wy-kb3-tile`)

## 0. Theorem and exact cost formulas

**Theorem.** For every quadruple of integers `B ≥ 8`, `t ≥ 2` (`m = 2^t`), `s ≥ 0` (`b = 2^s`), and uniform chunk
width `g ≥ 2` dividing `m` (putting `K = m / g`, `Q_G = K · 2^g`, `H = C(B, 3)`, `P_pairs = C(B, 2)`,
`n_0 = H · m^3 · b`, `eb = (B − 2) · m · b`, and 4 KiB block size `w = 32,768`) satisfying the single-block
non-packing condition `w / 2 < eb ≤ w` (`16,384 < eb ≤ 32,768`), there is a two-server information-theoretic PIR
scheme (`wy-kb3-tile`) for databases of `n_0` bits with:
- **Perfect correctness** (`ε_c = 0`, `kc = p`) and **perfect one-server privacy** (`ε_p = 0`, `kp = p`),
- **Identical per-server quantities** (`j ∈ {1, 2}`):
  - `S_j = (P_pairs · Q_G^2 − 1) · w + eb` (with `N_rec = P_pairs · Q_G^2` records: records `0..N_rec − 2` start on
    block boundaries with `w − eb` alignment-gap zeros required by `2·eb > w` to keep record `idx + 1` inside one
    4 KiB block; final record `N_rec − 1` stores `eb` bits with zero trailing suffix),
  - `R_j = B_j = P_pairs · K^2`,
  - `U_j = P_pairs · K^2 · eb` (`≤ w · B_j`),
  - `G_A,j = B · m · b · (C(B − 1, 2) · K^2 − 1)`,
  - `G_P,j = 3 · H · m · b · (Q_G − K − m) · (Q_G − K)`,
  - `C_q,j = B · m`, `C_a,j = B · m · b`,
- **Client gate counts:**
  - `G_Q = U(B, 3) + (4·B − 9)·t + B · GDec(t) + B · m`, where `U(B, 3)` is the exact procedure-defined gate count of
    `build_unrank_state(B, 3)` in `costs.py` (`U(26, 3) = 785`, `U(50, 3) = 2,006`),
    `Dec_pow2(1) = 0`, `Dec_pow2(k) = Dec_pow2(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k` (`k ≥ 2`), and
    `GDec(1) = 2`, `GDec(k) = GDec(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k` (`k ≥ 2`),
  - `G_R = 3·B·m·b + 2·b − 3`.

**Headline point at `n = 10^{10}` bits (`k50_t5s4_g8`: `B = 50, t = 5, s = 4, g = 8`, `m = 32, b = 16, K = 4`, `pad`):**
`n_0 = 10,276,044,800 ≥ 10^{10}`, `eb = 24,576 ∈ (16,384, 32,768]`, yielding:
- **`W = 1,123,916,800`** (`R = B_blk = 19,600`, `G_A = 481,664,000`),
- **`S = 42,090,679,492,608`** (`42.09T ≤ 10^{14}`),
- **`C = 27,200`** (`C_q = 1,600`, `C_a = 25,600`),
- **`L = 83,890`** (`G_Q = 7,061`, `G_R = 76,829`),
- **`P = 72,429,898,948,608`** (`72.43T`),
- **`W · C = 30,570,536,960,000`** (`3.0571 × 10^{13}`), **`W · L = 94,285,380,352,000`** (`9.4285 × 10^{13}`).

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

where for each unordered pair `{a, b_p}` (`P_pairs = C(B, 2)` pairs, indexed `pair_idx ∈ [P_pairs]`) and each
`(c_a, m_a, c_b, m_b) ∈ ([K] × {0, 1}^g)^2` (`Q_G^2` records per pair, `N_rec = P_pairs · Q_G^2` total records, with
`Q_G = K · 2^g`), the table record `T_{a, b_p}[c_a, m_a, c_b, m_b]` packs all `B − 2` third blocks `p ∉ {a, b_p}`,
all `m` offsets `x_p ∈ [m]`, and all `b` word bits `j ∈ [b]` into one contiguous payload of `eb = (B − 2) · m · b` bits.

### 1.2 Block layout and exact `rules.md` §5 kind-1 compliance

Assign every record `(pair_idx, c_a, c_b, m_a, m_b)` its flat record index

    idx(pair_idx, c_a, c_b, m_a, m_b) = ((pair_idx · K + c_a) · K + c_b) · 2^{2g} + (m_a · 2^g + m_b) ∈ [0, N_rec).

Under the theorem hypothesis `w / 2 < eb ≤ w`:
1. **Single-block records (`r_blk = 1` unconditionally) and zero-gate addressing:** Every record fits inside a single
   `w`-bit block (`eb ≤ w`). For every fixed `(pair_idx, c_a, c_b)`, the `2^{2g}` records as `(m_a, m_b)` varies over
   `{0, 1}^{2g}` occupy the contiguous, `2^{2g}`-aligned block range
   `[base, base + 2^{2g})` where `base = ((pair_idx · K + c_a) · K + c_b) · 2^{2g}` is a compile-time constant whose
   low `2g` bits are `0`. Thus the block address of `T_{a, b_p}[c_a, u_a[c_a], c_b, u_b[c_b]]` is literally the wired
   concatenation `(base ≫ 2g) ∥ u_a[c_a] ∥ u_b[c_b]` — requiring **0 address gates** and **0 stride multiplication**
   for every permitted parameter quadruple `(B, t, s, g)`!
2. **Intermediate alignment gaps (`idx ∈ {0, …, N_rec − 2}`):** Record `idx` occupies bits `[idx · w, idx · w + eb)`
   of `DS_j`, followed by `w − eb` alignment-gap zero bits `[idx · w + eb, (idx + 1) · w)` so that record `idx + 1`
   starts at block boundary `(idx + 1) · w` and lies entirely within block `idx + 1`. Because **`eb > w / 2`**
   (`2 · eb > w`), placing record `idx + 1` at any offset `< (idx + 1) · w` without this alignment gap would force
   record `idx + 1` to cross the block boundary `(idx + 1) · w` and straddle two 4 KiB blocks, increasing the server's
   block-read cost `R` whenever record `idx + 1` is fetched. Hence every intermediate alignment gap strictly keeps the
   immediately following record within its single 4 KiB block (`rules.md` §5 kind 1: *"nor are unused positions that
   the proof shows keep later records within their blocks"*).
3. **Zero unused final suffix (`idx = N_rec − 1`):** The final record `N_rec − 1` occupies bits
   `[(N_rec − 1) · w, (N_rec − 1) · w + eb)` with **no trailing suffix**, matching `rules.md` §5 Placement and giving
   exact storage `S_j = (N_rec − 1) · w + eb = (P_pairs · Q_G^2 − 1) · w + eb`.
4. **All `N_rec · eb` payload bits are live:** Since `q_j` is marginally uniform over `{0, 1}^{B·m}`, every
   `(m_a, m_b) ∈ {0, 1}^{2g}` (including `m_a = 0` or `m_b = 0`) is read on `2^{-2g}` of executions, and all `eb`
   payload wires feed the XOR trees of `Answer_j` (contributing `U_j = P_pairs · K^2 · eb` used bits per query;
   entries with `m_a = 0` or `m_b = 0` store `0^{eb}` with `0` preprocessing gates).

### 1.3 Protocol

- **Preprocess (`Preprocess_1, Preprocess_2`):** Both servers compute all `C(B, 2)` pair tables via the shared-1D /
  disjoint-2D per-triple circuit `build_preprocess_triple` across all `H = C(B, 3)` disjoint triples and `b` word bits.
- **Query (`Query(i; u)`):** On `i = (c_w, x_1, x_2, x_3, r)` and uniform `u ∈ {0, 1}^{B·m}`, compute the weight-3
  indicator `oh ∈ {0, 1}^{B·m}` via `build_query(B, t)`, send `q_1 = u` to server 1 (free wiring) and
  `q_2 = u ⊕ oh` to server 2 (`C_q,j = B·m`), and keep `(oh, c_w)` as client state.
- **Answer (`Answer_j(q_j)`):** For every pair `{a, b_p}` (`C(B, 2)` pairs) and every chunk pair `(c_a, c_b) ∈ [K]^2`,
  server `j` reads the single block `idx(pair_idx, c_a, c_b, u_a[c_a], u_b[c_b])` (`0` address gates, `0` server MUX
  gates), reading `R_j = B_j = P_pairs · K^2` pairwise distinct blocks (`U_j = P_pairs · K^2 · eb` used bits), and XORs
  the `C(B − 1, 2) · K^2` terms per output bit `(p, x_p, j)` to emit `a_j = D(q_j) ∈ {0, 1}^{B·m·b}` (`C_a,j = B·m·b`).
- **Reconstruct (`Reconstruct(oh, a_1, a_2, c_w)`):** For each `j ∈ [b]`, compute
  `word[j] = ⊕_{q=0}^{B·m − 1} (oh[q] ∧ (a_1[q, j] ⊕ a_2[q, j]))`, then select `word[c_w]` via the `3·(b − 1)`-gate
  MUX tree `M(b, 1)`.

## 2. Correctness (`ε_c = 0`) and Privacy (`ε_p = 0`)

- **Correctness:** For every `j ∈ [b]`, the bilinear chunk decomposition evaluates `D[p, x_p, j](q_j)` identically
  (all `P_pairs · K^2` reads hit distinct blocks in distinct `(pair_idx, c_a, c_b)` ranges). Since `q_2 = q_1 ⊕ oh`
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

`build_query(B, t)` receives the `3t + ⌈log₂ H⌉` index wires `(x_1, x_2, x_3, s)` (LSB first) and `B·m` uniform coin
wires `u`, and consists of four stages:

#### Stage 1: Uniform structural colex unranking `build_unrank_state(B, 3)` (`U(B, 3)` gates, `0` extra control gates)

`build_unrank_state(c, s_wires, B, 3)` runs the uniform structural colex unranking circuit for `k = 3` elements out
of `B ≥ 8` (identical to the accepted `1cbfc48c` unranking engine, with Rule 5b completely removed), maintaining
physical state flags `τ_t` (`t ∈ T ⊆ {1, 2, 3}`; initially `τ_3 = 1`, `τ_0` emits no gate) and a residual bus `s`
(initially `s_0`, width `⌈log₂ C(B, 3)⌉`), using signed literals `(wire, polarity)` so all internal negations are
absorbed into 2-input gate tables. At compile time, for every reachable true remaining count `t* ∈ {0, 1, 2, 3}` it
tracks:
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

**Zero-gate slot-control reuse:** By (I1), at step `p` (`p = B − 1` down to `0`), `T_pre[p] = (τ_2, τ_3)` holds
`([t* = 2], [t* = 3])` before deciding block `p`. Whenever `active_lits[p] = 1` (`p ∈ {b_1, b_2, b_3}`),
`p = b_3 ⇔ τ_3 = 1`, `p = b_2 ⇔ τ_2 = 1`, and `p = b_1 ⇔ τ_2 = τ_3 = 0`. For every `B ≥ 8`, every `τ_2`
(`1 ≤ p ≤ B − 3`) and `τ_3` (`2 ≤ p ≤ B − 2`) is non-constant (`{0, 1, B − 1}` vs `{B − 3, B − 2, B − 1}` for `τ_2`;
`{0, 1, 2}` vs `{0, 1, B − 1}` for `τ_3`) and is already used inside `build_unrank_state`, adding `0` extra gates.

#### Stage 2: Per-block offset routing (`(4·B − 9)·t` gates)

Compute `d12 = x_1 ⊕ x_2`, `d13 = x_1 ⊕ x_3`, `d23 = x_2 ⊕ x_3` (`3t` gates); then `coord[0] = x_1` (`0` gates),
`coord[1] = x_1 ⊕ (τ_2^{(1)} ∧ d12)` (`2t` gates), `coord[p] = (x_1 ⊕ (τ_2^{(p)} ∧ d12)) ⊕ (τ_3^{(p)} ∧ d13)` for
`2 ≤ p ≤ B − 3` (`4t` gates each), `coord[B − 2] = x_2 ⊕ (τ_3^{(B−2)} ∧ d23)` (`2t` gates), `coord[B − 1] = x_3`
(`0` gates), absorbing all polarities via `_and_lit`/`_xor_lit` with `0` NOT gates.

#### Stage 3: Recursive gated power-of-two decoders (`B · GDec(t)` gates)

For each `p ∈ [B]`, `build_gated_onehot_pow2_lits(c, coord[p], active_lits[p])` outputs `oh[p, j] = active_lits[p] ∧
[coord[p] = j]` (`j ∈ [2^t]`): `GDec(1) = 2`, `GDec(t) = GDec(⌊t/2⌋) + Dec_pow2(⌈t/2⌉) + 2^t` (`Dec_pow2(1) = 0`,
`Dec_pow2(k) = Dec_pow2(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k`).

#### Stage 4: Masking (`B · m` gates)

`q_2 = u ⊕ oh` (`B · m` XOR gates). Summing Stages 1–4 gives `G_Q = U(B, 3) + (4·B − 9)·t + B · GDec(t) + B · m`.

`costs.small_case_test()` exhaustively verifies BOTH colex-membership outputs (`member_lits` and `T_pre` vs
`colex_subsets(B, 3)`) AND exact `(I1)–(I3)` (without exception) at `B ∈ {8, 9, 10, 12, 15, 16}` AND BOTH listed
native sizes `B = 26` (`2,600` ranks) and headline `B = 50` (`19,600` ranks, 100% branch coverage including
`iv_hull_collapse` and `block_hull_collapse`), restricted ODCs on `Query_ind(B, t)` and both `build_unrank_state(26, 3)`
and `build_unrank_state(50, 3)`, and global non-descendant irredundancy on all non-unrank gates and `GDec(1..8)`.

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

**Global honest-execution non-descendant wire-replacement proof (`rules.md` §5 kind 3) for all `B ≥ 8, t ≥ 2, s ≥ 0`:**
- *Stage 1 (`d[q, j], p[q, j], acc[q, j]` for each word bit `j ∈ [b]`):* Fixing `c_w = j` makes every gate in copy `j`
  observable at `out` identically to the `b = 1` circuit (`wy-kb3`), while setting all database bits outside word bit
  `j` to `0` makes all wires of copies `j' ≠ j` equal `0` identically (separating copy `j` from every wire of copies
  `j' ≠ j` as well as `c_w` bits). Inside copy `j`, setting `x = 0` rules out `1`, all `oh[r], ¬oh[r]`, and all negated
  non-`oh` wires; for every `q ∈ [B·m]` and every non-descendant wire `w ∈ {a_1[r, j], a_2[r, j], d[r, j], p[r, j], acc[r, j]}`,
  the explicit single-bit-database witnesses (`u = 0` vs `u = 1_Q` for `a_1, a_2`; triple omitting `r` for `d[r], p[r]`;
  shifted offset `x_q ⊕ 1` for `p[q]` vs `a_1[q], a_2[q], d[q]`; complementary triple omitting `p_q` for `d[q]/p[q]` vs
  `acc[r]`; and the 3-case triple witness for `acc[q]` vs `acc[r]` (`r < q`)) separate every gate from every
  non-descendant wire.
- *Stage 2 (`M(b, 1)` MUX tree):* Fixing any target triple and varying the `b` independent target word bits
  `(x[tgt, 0], …, x[tgt, b − 1]) ∈ {0, 1}^b` and `c_w ∈ [b]` realizes all `{0, 1}^b × [b]` inputs to `M(b, 1)` on
  honest executions, where every MUX gate `(d, m, o)` is uniquely determined on disjoint subtrees.

`costs.small_case_test()` mechanically verifies global non-descendant wire-replacement irredundancy for **all `145`
gates** of `build_reconstruct_tiled` on honest executions of `K_6^(3), m = 4, b = 2, g = 2`!

## 5. Exact evaluation of headline point `k50_t5s4_g8` at `n = 10^{10}` (`pad`, `rules.md` §5.1)

Set `B = 50, t = 5, s = 4, g = 8` (`m = 32`, `b = 16`, `K = 32 / 8 = 4`, `Q_G = 4 · 2^8 = 1,024`,
`H = C(50, 3) = 19,600`, `P_pairs = C(50, 2) = 1,225`, `C(49, 2) = 1,176`):
- `n_0 = 19,600 · 32^3 · 16 = 19,600 · 32,768 · 16 = 10,276,044,800 ≥ 10^{10}` (`pad` applies directly with `0` conversion overhead).
- `eb = (50 − 2) · 32 · 16 = 48 · 512 = 24,576`, satisfying `16,384 = w / 2 < eb ≤ w = 32,768` (`2 · eb = 49,152 > 32,768`).
- `N_rec = 1,225 · 1,024^2 = 1,225 · 1,048,576 = 1,284,505,600`.
- `S = (1,284,505,600 − 1) · 32,768 + 24,576 = 42,090,679,500,800 − 8,192 = 42,090,679,492,608` (`5·10^9 ≤ S ≤ 10^{14}`).
- `R = B_blk = 1,225 · 4^2 = 1,225 · 16 = 19,600`; `U = 19,600 · 24,576 = 481,689,600 ≤ 32,768 · 19,600 = 642,252,800`.
- `G_A = 50 · 32 · 16 · (1,176 · 16 − 1) = 25,600 · 18,815 = 481,664,000`.
- `W = 32,768 · 19,600 + 481,664,000 = 642,252,800 + 481,664,000 = 1,123,916,800`.
- `C_q = 50 · 32 = 1,600`; `C_a = 50 · 32 · 16 = 25,600`; `C = 1,600 + 25,600 = 27,200`.
- `G_P = 3 · 19,600 · 32 · 16 · (1,024 − 4 − 32) · (1,024 − 4) = 30,105,600 · 988 · 1,020 = 30,339,219,456,000`.
- `P = S + G_P = 42,090,679,492,608 + 30,339,219,456,000 = 72,429,898,948,608`.
- `Dec_pow2(2) = 4`, `Dec_pow2(3) = 0 + 4 + 8 = 12`, `GDec(2) = 2 + 0 + 4 = 6`,
  `GDec(5) = GDec(2) + Dec_pow2(3) + 32 = 6 + 12 + 32 = 50`.
- `U(50, 3) = 2,006`; `(4·50 − 9)·5 = 191 · 5 = 955`; `50 · 50 = 2,500`;
  `G_Q = 2,006 + 955 + 2,500 + 1,600 = 7,061`.
- `G_R = 3 · 50 · 32 · 16 + 2 · 16 − 3 = 76,800 + 32 − 3 = 76,829`.
- `L = 7,061 + 76,829 = 83,890`.
- `W · C = 1,123,916,800 · 27,200 = 30,570,536,960,000` (`3.0571 × 10^{13}`).
- `W · L = 1,123,916,800 · 83,890 = 94,285,380,352,000` (`9.4285 × 10^{13}`).

Secondary listed native point `k26_t6s4_g8` (`B = 26, t = 6, s = 4, g = 8`, `m = 64, b = 16, K = 8, Q_G = 2,048`,
`eb = 24,576 ∈ (16,384, 32,768]`): `n_0 = 10,905,190,400`, `U(26, 3) = 785`, `GDec(6) = 90`, `G_Q = 5,359`,
`G_R = 79,901`, `L = 85,260`, `W = 1,192,728,576`, `S = 44,667,659,870,208`, `C = 28,288`, `P = 76,864,382,558,208`.

## 6. Native points

`costs.py` declares `k50_t5s4_g8` (headline) and `k26_t6s4_g8`, with no direct sums nominated.

## 7. Relation to published work

- **Source.** Unifies our accepted 2D-tiled `K_6^(3)` Woodruff–Yekhanin PIR (`wy-tile-3d` rev 2, `ababe25d`) with
  our accepted complete-hypergraph `K_B^(3)` unrank-state Query (`wy-kb3` rev 2, `1cbfc48c`) and uniform structural
  colex unranking (`e6afb18a`).
- **What is new here.** Scaling 2D bilinear chunk tiling from `K_6^(3)` (`C(6, 3) / (6^3/6) = 55.6%` cubic density)
  to `K_{50}^(3)` (`C(50, 3) / (50^3/6) = 94.1%` cubic density) with uniform 8-bit chunks (`m = 32, b = 16, g = 8, K = 4`,
  `Q_G = 1,024 = 2^{10}`, single-block `eb = 24,576 ∈ (w/2, w]` with zero final-record suffix) slashes communication `C`
  by **46.3%** (`50,688 → 27,200`), client work `L` by **44.5%** (`151,096 → 83,890`), storage `S` by **53.5%**
  (`90.48T → 42.09T`), and preprocessing `P` by **59.5%** (`178.88T → 72.43T`), achieving **new `#1` records on both
  `W · C` (`3.0571 × 10^{13}`, `−27.04%` vs `ababe25d`!) and `W · L` (`9.4285 × 10^{13}`, `−24.52%` vs `ababe25d`!)**
  with perfect correctness and perfect privacy.
