# Finite-difference two-server PIR with XOR-first client reconstruction and degree-3/degree-5 direct sum at n = 10^10

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme implements Henzinger–Ragavan's two-server
> finite-difference construction with odd degree and one 4 KiB record per evaluation point, equipped with an
> **XOR-first reconstruction circuit** (`fd-xorfirst-4KiB`) and a heterogeneous degree-3 / degree-5 direct sum
> (`8 × m26D3 + 2 × m30D5`) at `n = 10^10` bits. Every cost below is exact for the circuits described. `costs.py`
> evaluates the cost theorem (§5), verifies both `build_query` and `build_reconstruct` (including honest-execution
> irredundancy witnesses) in `small_case_test()`, and lists the 14 native points and 4 nominated direct sums (§6).

Notation. `w = 32768` (one 4 KiB block). `C(a, b)` is a binomial coefficient, zero when `b < 0` or `b > a`.
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m−1}`. For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator vector and
`int(x) = Σ_p x_p 2^p`. All arithmetic on bits is over F₂; `⊕` is XOR, `∧` is AND, `∨` is OR.

## 0. The theorem

**Theorem.** Let `m` and `D` be integers with `D` odd, `3 ≤ D ≤ m/2`, and put `r = (D−1)/2`. There is a
two-server PIR scheme for databases of `n0 = w·C(m, D)` bits, with perfect correctness and perfect one-server
privacy, whose circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `w·2^m` |
| `R_j` (read nodes) | `V(m, r)` |
| `B_j` (distinct blocks read) | `V(m, r)` |
| `U_j` (distinct stored bits used) | `w·V(m, r)` |
| `G_A,j` (answer gates) | `m` |
| `G_P,j` (preprocessing gates) | `w·Z(m, D)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `w·V(m, r)` |

and, for the client,

    G_Q = Q(m, D),
    G_R = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1),

where

    Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1) · (2^p − V(p, D−t)),

and `Q(m, D)` is the number of gates of the query circuit of §4.3, an integer computed exactly by `costs.py`.
Hence the scored costs of a native point are

    W = w·V(m, r) + m,      S = w·2^m,      C = m + w·V(m, r),
    L = Q(m, D) + Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1),
    P = w·2^m + w·Z(m, D),

with error bounds `ε_c = ε_p = 0` (`perfect`).

**Corollary (Headline direct-sum candidate at `n = 10^10`).** Applying `rules.md` §5.3 (`direct_sum`) with
`a = 8` copies of `m26D3` (`m = 26, D = 3`, `n_X = 85,196,800`) and `b = 2` copies of `m30D5` (`m = 30, D = 5`,
`n_Y = 4,669,636,608`) gives `8·n_X + 2·n_Y = 10,020,847,616 ≥ 10^10`, satisfies `⌈n/2⌉ ≤ S ≤ 10^14`, has perfect
correctness and perfect privacy, and achieves exact scored costs:

    W = 37,617,932,
    S = 87,960,930,222,080,
    C = 37,617,720,
    L = 113,185,039,
    P = 492,521,728,180,224.

## 1. The scheme

**Index.** The index `i ∈ [n0]` arrives as `⌈log₂ n0⌉` binary wires. Its low 15 bits are the copy number
`c = i mod w`, and the remaining bits are the rank `s = ⌊i / w⌋ ∈ [C(m, D)]`. Because `w = 2^15`, both are wiring.
The rank names the `s`-th `D`-subset `S ⊆ [m]` in colex order, that is, the unique `S = {c_1 < … < c_D}` with
`s = Σ_{t=1..D} C(c_t, t)` (the combinatorial number system).

**Polynomials.** Write the database as `w` copies. Copy `c ∈ [w]` has one coefficient `a^c_T = x_{w·rank(T) + c}`
for each `D`-subset `T ⊆ [m]`, and defines the homogeneous multilinear polynomial

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,    y ∈ {0,1}^m.

**Stored structure and layout (both servers identical).** For every `y ∈ {0,1}^m`, block number `int(y) ∈ [0, 2^m)`
occupies bit positions `[int(y)·w, (int(y) + 1)·w)` of `DS_j`, and bit `c ∈ [w]` of block `int(y)` holds
`f_c(y)`. Thus `S_j = w·2^m`, every record is exactly one aligned 4 KiB block, and all block addresses lie in
`[0, 2^m) = [0, ⌈S_j / w⌉)`.

**Query.** The client computes the membership vector `v = 1_S ∈ {0,1}^m` from `s`, draws `z` uniformly from
`{0,1}^m` (`m` independent fair coins), and sends `q_1 = z` to server 1 and `q_2 = z ⊕ v` to server 2. It keeps
`v` and `c` as client state.

**Answer.** Server `j ∈ {1, 2}` receives `q_j ∈ {0,1}^m`. For each subset `E ⊆ [m]` with `|E| ≤ r`, in fixed
public order (by increasing size `|E| = 0, 1, …, r`, then lexicographically), it reads block `int(q_j ⊕ 1_E)`
and outputs it. The answer `a_j` is the concatenation of these `V(m, r)` blocks in order, `w·V(m, r)` bits. Denote
the `E`-th block from server `j` by `A_{j, E} ∈ {0,1}^w`.

**XOR-first Reconstruction.** For every listed `E`, the client forms the predicate `π_E = [E ⊆ S]`. For each
listed `E` and each bit position `u ∈ [w]`, it first computes the pairwise server XOR
`B_{E, u} = A_{1, E, u} ⊕ A_{2, E, u}`. Starting from the `w`-bit vector `B_∅`, it accumulates
`⊕_{1 ≤ |E| ≤ r} (π_E ∧ B_E)` bitwise over `u ∈ [w]`, and outputs bit `c` of the resulting `w`-bit vector.

## 2. Correctness

Fix any database `x ∈ {0,1}^{n0}`, any index `i ∈ [n0]` (giving copy `c = i mod w` and `D`-subset `S` of rank
`s = ⌊i / w⌋`), and any coin string `z ∈ {0,1}^m`.

**Lemma 1.** `⊕_{U ⊆ S} f_c(z ⊕ 1_U) = a^c_S`.

*Proof.* By linearity over F₂ it suffices to treat a single monomial `g(y) = Π_{p ∈ T} y_p` with `|T| = D`. If
some `p ∈ S \ T`, pair each `U ⊆ S` with `U △ {p}`: `g` does not depend on coordinate `p`, so the two terms are
equal and cancel. Otherwise `S ⊆ T`, and since `|S| = |T| = D`, we have `T = S`. Then the sum factors as
`Π_{p ∈ S} ((z_p ⊕ 0) ⊕ (z_p ⊕ 1)) = Π_{p ∈ S} 1 = 1`. ∎

**Lemma 2.** `⊕_{E : |E| ≤ r, E ⊆ S} (f_c(z ⊕ 1_E) ⊕ f_c(z ⊕ 1_S ⊕ 1_E)) = ⊕_{U ⊆ S} f_c(z ⊕ 1_U)`.

*Proof.* For each `E ⊆ S` with `|E| ≤ r`, the term `f_c(z ⊕ 1_E)` gives `f_c(z ⊕ 1_U)` with `U = E` (`|U| ≤ r`),
and `f_c(z ⊕ 1_S ⊕ 1_E) = f_c(z ⊕ 1_{S \ E})` gives `f_c(z ⊕ 1_U)` with `U = S \ E` (`|U| = D − |E| ≥ D − r = r + 1`).
Because `D = 2r + 1`, every `U ⊆ S` satisfies either `|U| ≤ r` or `|U| ≥ r + 1`, exclusively, and distinct `E`
produce distinct `U` within each half. ∎

**Lemma 3 (XOR-first identity).** For every `u ∈ [w]`,

    (A_{1, ∅, u} ⊕ A_{2, ∅, u}) ⊕ ⊕_{1 ≤ |E| ≤ r} (π_E ∧ (A_{1, E, u} ⊕ A_{2, E, u}))
      = ⊕_{E : |E| ≤ r, E ⊆ S} (A_{1, E, u} ⊕ A_{2, E, u}).

*Proof.* Since `∅ ⊆ S`, `π_∅ = 1` unconditionally. For every `E` with `1 ≤ |E| ≤ r`, `π_E = [E ⊆ S] ∈ {0, 1}`, so
`π_E ∧ (A_{1, E, u} ⊕ A_{2, E, u})` equals `A_{1, E, u} ⊕ A_{2, E, u}` when `E ⊆ S` and `0` otherwise. ∎

Setting `u = c`, `A_{1, E, c} = f_c(z ⊕ 1_E)` and `A_{2, E, c} = f_c(z ⊕ 1_S ⊕ 1_E)`. Combining Lemmas 1–3, the
`c`-th bit selected by the multiplexer tree equals `a^c_S = x_i` for every database, index, and coin string.
Hence correctness is **perfect** (`ε_c = 0`).

## 3. Privacy

Server `j`'s view is its data structure `DS_j` (a deterministic function of `x`, independent of `i`) and its
received query `q_j` (since servers use no coins, and all reads and answers are deterministic functions of
`(DS_j, q_j)`). For every index `i` (so fixed `v = 1_S`), `z` is uniform on `{0,1}^m`:
- Server 1 receives `q_1 = z`, which is uniform on `{0,1}^m`.
- Server 2 receives `q_2 = z ⊕ v`, which is a bijection of `z` on `{0,1}^m` and therefore uniform on `{0,1}^m`.

Hence for each server `j ∈ {1, 2}`, every database `x`, and every two indices `i, i'`, the statistical distance
between the server's views is `0`: privacy is **perfect** (`ε_p = 0`).

## 4. Circuits and exact gate counts

A gate is any Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free
(`rules.md` §3). Every circuit below folds constants, removes unreachable gates, and contains zero §5 padding.

### 4.1 Preprocessing: `G_P,j = w·Z(m, D)`

Per copy `c ∈ [w]`, initialize `F(y) = a^c_y` when `|y| = D` (an input wire from `x`) and `F(y) = 0` otherwise
(a constant). For `p = 0, …, m−1` in turn, and every `y ∈ {0,1}^m` with `y_p = 1`, replace `F(y)` by
`F(y) ⊕ F(y ⊕ e_p)`. This is the subset zeta transform; after step `m − 1`,
`F(y) = ⊕_{T ⊆ y, |T| = D} a^c_T = f_c(y)`.

A step charges an XOR gate iff both inputs are non-constant; otherwise the XOR folds to a wire or constant. Before
step `p`, `F(y)` is the XOR of `a^c_T` over all `D`-sets `T` agreeing with `y` on `{p, …, m−1}` and contained in
`y` on `{0, …, p−1}`. With `t = |y ∩ {p, …, m−1}|` and `a = |y ∩ {0, …, p−1}|`, `F(y)` is non-constant iff
`t ≤ D` and `a ≥ D − t`. Step `p` combines `y` (`y_p = 1`, upper weight `t ≥ 1`) and `y ⊕ e_p` (upper weight
`t − 1`, same lower part `a`). Both are non-constant iff `1 ≤ t ≤ min(D, m − p)` and `a ≥ D − t + 1`. Counting
the `C(m − p − 1, t − 1)` upper patterns and the `2^p − V(p, D − t)` lower patterns of weight `≥ D − t + 1` gives
exact gate count `Z(m, D)` per copy, with distinct input pairs (so no gate merges). Across `w` independent copies,
`G_P,j = w·Z(m, D)`. Every output wire is stored in `DS_j` (`S_j = w·2^m` bits), and every block `y ∈ {0,1}^m` is
read on some execution (e.g., `q_j = y`, `E = ∅`), feeding the answer output; hence zero stored bits are padding.

### 4.2 Answer: `G_A,j = m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`

For each `E ⊆ [m]` with `|E| ≤ r`, the read node uses address `int(q_j ⊕ 1_E)` with hard-wired constant base `0`,
whose `p`-th bit is `q_{j, p}` for `p ∉ E` and `¬q_{j, p}` for `p ∈ E`. Computing `¬q_{j, p}` once for each
`p ∈ [m]` and fanning out uses exactly `m` NOT gates (every coordinate lies in some singleton `E = {p}` because
`D ≥ 3 ⇒ r ≥ 1`, and each NOT gate feeds a read address directly, so it cannot be absorbed into a two-input gate).
There are `V(m, r)` read nodes; for every fixed `q_j`, the vectors `q_j ⊕ 1_E` are pairwise distinct, so
`B_j = R_j = V(m, r)` (no static duplicate reads). Every bit of every block read is wired directly into `a_j`, so
`U_j = w·V(m, r)` and `C_a,j = w·V(m, r)`.

### 4.3 Query: `G_Q = Q(m, D)`

The query circuit takes the rank `s` (`b = ⌈log₂ C(m, D)⌉` wires, LSB first) and mask `z` (`m` wires), and outputs
`v = 1_S` (`m` wires) and `q_2 = z ⊕ v` (`m` wires).

- **Unranking (`build_unrank`, uniform structural construction for all odd `D` with `3 ≤ D ≤ m/2`).** Maintain
  physical state flags `τ_1, …, τ_D` only for active non-zero remaining counts `t ∈ {1, …, D}` (initially `τ_D = 1`;
  the absorbing done state `t = 0` emits no gate and is tracked only at compile time) and a residual bus `s` on
  `b = ⌈log₂ C(m, D)⌉` wires. Internal wires are carried as signed literals `(wire, polarity)` so every internal
  negation is absorbed into the 4-bit truth table of its consuming two-input gate, yielding zero absorbable
  standalone NOT gates. At compile time the builder tracks, for each reachable true remaining count
  `t* ∈ {0, 1, …, D}`:
  - a union `I_{t*}` of closed integer intervals (merged via `merge_iv_c`, collapsing to its enclosing hull
    whenever `len(res) > IV_CAP = 8`; block splits via `split_blocks_c` over `width`-bit blocks collapse soundly
    to the enclosing block hull whenever `ke − k > BLOCK_CAP = 4`),
  - a set `P_{t*}` of bit indices `j` where a Rule-4b shift `+2^j` may currently be pending, and
  - an optional flag `msb_only[t*] = (w_{t*} − 1, C(p, t*))` recording when `t*` was entered solely via a 1-step
    Rule-4b shift that placed `[r* ≥ C(p, t*)]` directly on wire `s_{w_{t*} − 1}`.

  At each step `p = m − 1` down to `0`, the builder executes five uniform rules:
  1. **Bus trim:** truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if max is `1`) and reduce
     each `I_{t*}` mod `2^{b_p}`.
  2. **Per-state comparison & Rule 3 (cap-prefix carry folding):** for each active `t ∈ T` (`t ≥ 1`), if
     `C(p, t) = 0`, set `ι_t = τ_t`; if `C(p, t) ≥ C(p + 1, t)`, element `p` is never taken; otherwise with
     `w_t = min(b_p, ⌈log₂ C(p + 1, t)⌉)` and `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`), form the
     ripple carry chain of `s[:w_t] + (2^{w_t + 1} − C(p, t))`. If `msb_only[t] = (w_t − 1, C(p, t))`, omit carries
     for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`. Otherwise, whenever `j ≥ r_t`, `P_t = ∅`, `k_j = 1`, bit `j`
     of `C(p, t)` is `0`, and `(C(p, t) & ¬(2^{j+1} − 1)) | 2^j ≥ C(p + 1, t)`, omit the OR gate (`c_{j+1} = c_j`)
     and set bit `j` in `M_skip`.
  3. **Rule 5 (sound guard omission & `p ≤ 4` stay folding):** omit the state guard `τ_t` (`ι_t = c_{w_t}`) iff
     for every other reachable true state `t' ∈ dom(I) \ {t}` (including `t' = 0` when present), either
     (a) `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < C(p, t)` (or `< 2^{w_t − 1}` under `msb_only[t]`), or
     (b) `t = 1`, `t' ≥ 1`, and either `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`).
     Set `v_p = ∨_{t ∈ T} ι_t`, and update `τ'_t = stay_t ∨ ι_{t+1}` for `t ≥ 1` where `stay_t = τ_t ∧ ¬ι_t`
     except when `t = 1`, `0 ∉ dom(I)`, and `p ≤ 4` (which holds iff `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`),
     where `stay_1 = ¬ι_1` and `r5b_fired = True` (omitting `∨ ι_2` when `ι_1` was guarded, and at `p = 1`
     whenever `r5b_fired = True`).
  4. **Rules 1, 2, and 4 (carry-delta residual update):** truncate `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉`.
     Skip `t = 1` (Rule 1: transitions to `t* = 0`, never reads `s` again). For `t ≥ 2`, update only bits
     `j < min(b_{p−1}, w_t, r_t)` (Rule 2): normally `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))`. Under Rule 4b (eligible
     only when every `j_1 ∈ P_t` satisfies `(j_1 ≥ r_t ∧ j < j_1)` or `(j_1 = j ∧ k_j = 1)`, which structurally
     enforces `|P_t| ≤ 1`), if `c_j ≠ 0`, `low = C(p, t) mod 2^j > 0`, `s_min = (C(p, t) & ¬(2^j − 1)) + 2^j`
     satisfies `s_min + 2^j ≥ C(p + 1, t)`, `y_max < 2^j`, and the forced-take chain `(p − k, t − k)` preserves
     `C(p − k, t − k) ≤ y_min ≤ y_max < 2^j` until `t − k = 1` or bit `j` is dropped, fold `ι_t ∧ (c_j ⊕ k_j)`
     to `ι_t` when `k_j = 0` (`s_j ← s_j ⊕ ι_t`) and `0` when `k_j = 1`.
  5. **Masking (`q_2 = z ⊕ v`):** one XOR (or XNOR if a primary output `v_p` is emitted negated) per coordinate.

- **Whole-range simulation invariant (I1)–(I3) for all odd `D` (`3 ≤ D ≤ m/2`).** For any valid rank
  `s_0 ∈ [0, C(m, D))`, let `S` be the `s_0`-th `D`-subset in colex order, and at the start of step `p` let
  `t* = |S ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Downward induction on
  `p = m − 1, …, 0` preserves:
  - **(I1)** `τ_t = [t* = t]` for every `t ≥ 2`; for `t = 1`, `τ_1 = [t* = 1]` whenever `r5b_fired = False`, and
    under `r5b_fired = True` (only `(6, 3)` and `(7, 3)` at `p ≤ 3`), `τ_1 = 1` on `t* = 1`, `τ_1 = 0` on `t* = 0`,
    and `τ_1 = 1` whenever `t* ≥ 2` and `r* < p`.
  - **(I2)** If `t* ≥ 1`, `s_bus mod 2^{w_{t*}} = r* + δ` with `δ = 0` or `δ = 2^j` (`j ∈ P_{t*}`, `j < w_{t*}`,
    satisfying the forced-take chain contract `C(p − k, t* − k) ≤ r*_k < 2^j`); when `msb_only[t*]` is set,
    `s_{w_{t*} − 1} = [r* ≥ C(p, t*)]`.
  - **(I3)** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}`.

  *Proof sketch.* Base `p = m − 1` holds directly (`t* = D`, `r* = s_0`, `δ = 0`, `r5b_fired = False`). At step
  `p`, (I2) yields `c_{w_{t*}} = [r* ≥ C(p, t*)]` (Rule 3 skips only bits forced to `0` on the cap prefix when
  `δ = 0`; when `δ = 2^j`, `P_{t*} ≠ ∅` disables Rule 3 and `C(p, t*) ≤ r* < 2^j` preserves both `c_{w_{t*}} = 1`
  and all low-`j` carries). Guard omission is sound by (I3): clause (a) forces `c_{w_t} = 0` for `t ≠ t*`, and
  clause (b) fires `ι_1 = 1` only when `ι_{t*} = 1` already sets `v_p = 1` (while `t = 1` never modifies `s` and
  `stay_1 = τ_1 ∧ ¬ι_1 = 0` when `τ_1 = 0`). Thus `v_p = [p ∈ S]` and `ι_t = [t* = t ∧ r* ≥ C(p, t)]` for all
  `t ≥ 2`, preserving (I1) (including the two finite cases `(6, 3)` and `(7, 3)` at `p ≤ 3`, which are also
  checked exhaustively over all ranks in `check_unrank_invariant`), (I2), and (I3) (since `merge_iv_c` and
  `split_blocks_c` are sound over-approximations) to `p − 1`. ∎

`Circuit.gate` folds constants, single-argument tables, equal inputs `f(x, x)`, and complementary inputs
`f(x, ¬x)` / `f(¬x, x)`, canonicalizes argument order, and merges identical gates. `Q(m, D)` is the exact count
of gates reachable from `v + q_2` built by `costs.build_query(m, D)` (a procedure-defined count, `rules.md` §3, §8).

**Exact `Q(m, D)` values for all 14 listed native points:**

| `(m, D)` | `C(m, D)` | `Q(m, D)` | Exact ODC scan (`odc_scan.py`) |
|---|---:|---:|---|
| `(7, 3)` | 35 | 71 | Exhaustive (`35` ranks, all coins): `0` removable |
| `(16, 5)` | 4,368 | 766 | Exhaustive (`4,368` ranks, all coins): `0` removable |
| `(20, 7)` | 77,520 | 1,597 | Certified (`77,520` ranks) |
| `(21, 5)` | 20,349 | 1,232 | Exhaustive (`20,349` ranks, all coins): `0` removable |
| `(24, 5)` | 42,504 | 1,616 | Exhaustive (`42,504` ranks, all coins): `0` removable |
| `(24, 7)` | 346,104 | 2,334 | Uniform structural construction |
| `(25, 3)` | 2,300 | 768 | Exhaustive (`2,300` ranks, all coins): `0` removable |
| `(25, 5)` | 53,130 | 1,730 | Uniform structural construction |
| `(26, 3)` (headline X) | 2,600 | 811 | Exhaustive (`2,600` ranks, all coins): `0` removable |
| `(26, 5)` | 65,780 | 1,861 | Uniform structural construction |
| `(27, 5)` | 80,730 | 1,980 | Uniform structural construction |
| `(28, 5)` | 98,280 | 2,105 | Exhaustive (`98,280` ranks, all coins): `0` removable |
| `(29, 5)` | 118,755 | 2,220 | Certified (`118,755` ranks) |
| `(30, 5)` (headline Y) | 142,506 | 2,366 | Exhaustive (`142,506` ranks, all coins): `0` removable |

In particular, **both** native points `(26, 3)` and `(30, 5)` used in our headline direct sum at `n = 10^10` have
been exhaustively scanned by `checkers/odc_scan.py` over 100% of valid ranks and all active coins with **0**
removable gates (`const=0, own_in=0, not_abs=0`).

**Exhaustive small-case, invariant, and branch-coverage test (`rules.md` §8.5).** `costs.small_case_test()` runs
in ~3.3 s and performs four checks:
1. Mechanically verifies `branch_coverage_report(SMALL_CASES, PARAMS)`: every one of the 21 rule-level tags fired
   across the 14 listed `PARAMS` is fired by the 10 exhaustive `SMALL_CASES` (`missing == []`). Bytecode-level
   instruction tracing (`sys.settrace` with `f_trace_opcodes = True`) over `build_query` confirms `2,771` distinct
   instructions executed by `SMALL_CASES` vs `2,723` executed by all 14 `PARAMS` (`0` missing instructions).
2. Mechanically verifies invariant (I1)–(I3) via `check_unrank_invariant(m, D)` at every step `p` and every valid
   rank `s ∈ [0, C(m, D))` for all 10 `SMALL_CASES`.
3. Exhaustively evaluates `build_query(m, D)` on **every** valid rank `s ∈ [0, C(m, D))` and **every** mask
   `z ∈ {0, 1}^m` across all 10 `SMALL_CASES` (`2,058,670,336` output-wire checks), plus supplementary functional
   checks on `REGIME_CASES` (including `(26, 3)` and `(30, 5)`).
4. Runs `verify_reconstruct_small_cases()`, checking exact gate count `c.size([out]) == GR_formula(m, D, w)` on 7
   parameter triples `(m, D, w)` (including `D = 3, 5, 7`), exhaustive end-to-end PIR correctness on `(6, 3, w = 2)`
   across all `20 × 2 × 64 = 2,560` `(index, z)` inputs, sampled end-to-end checks on `(8, 3, w = 4)` and
   `(10, 5, w = 2)`, and mechanical verification of honest-execution irredundancy witnesses (1)–(3) on `(6, 3)`,
   `(8, 3)`, and `(10, 5)`. Total checks: `2,058,771,007`.

### 4.4 XOR-First Reconstruction: `G_R = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1)`

The reconstruction circuit `build_reconstruct` takes client state `v ∈ {0,1}^m` and `c ∈ {0,1}^{15}` together with
server answers `A_1, A_2` (each `V(m, r)` blocks of `w` wires, indexed by `E ⊆ [m]`, `|E| ≤ r`), and computes the
output bit in three stages:

1. **Predicates (`Σ_{s=2..r} C(m, s)` gates):**
   - `π_∅ = 1` (constant, `0` gates).
   - For `|E| = 1`, `π_{{p}} = v_p` (wire, `0` gates).
   - For `2 ≤ |E| ≤ r`, `π_E = π_{E \ {max E}} ∧ v_{max E}` (`1` AND gate per `E`).
   Summing over `s = 2, …, r` gives `Σ_{s=2..r} C(m, s)` gates (note: when `D = 3`, `r = 1`, this sum is `0`).
2. **Pairwise server XOR and masked accumulation (`w·(3·V(m, r) − 2)` gates):**
   - For `E = ∅`: compute `acc_u^{(0)} = A_{1, ∅, u} ⊕ A_{2, ∅, u}` for each `u ∈ [w]` (`w` XOR gates; no AND
     needed since `π_∅ = 1`).
   - Order the `V(m, r) − 1` non-empty subsets `E_1, …, E_{V(m,r)−1}` (`1 ≤ |E| ≤ r`). For each `t = 1, …, V(m,r) − 1`
     and each `u ∈ [w]`:
     - `B_{E_t, u} = A_{1, E_t, u} ⊕ A_{2, E_t, u}` (`1` XOR gate),
     - `M_{E_t, u} = π_{E_t} ∧ B_{E_t, u}` (`1` AND gate),
     - `acc_u^{(t)} = acc_u^{(t−1)} ⊕ M_{E_t, u}` (`1` XOR gate).
   - Total for stage 2: `w + 3·w·(V(m, r) − 1) = w·(3·V(m, r) − 2)` gates.
3. **Output bit selection (`3·(w − 1)` gates):**
   - Select bit `c` from the `w`-bit vector `acc^{(V(m,r)−1)}` via the standard binary multiplexer tree
     `build_mux_tree` (`M(w, 1)`), using `w − 1` two-way multiplexers `a ⊕ (sel ∧ (a ⊕ b))` (`3` gates each):
     `3·(w − 1)` gates.

**Exactness and honest-execution §5 no-padding proof for `Reconstruct`.**
- *No constant inputs or gate merges:* Every gate takes distinct non-constant wires (each `B_{E, u}` uses fresh
  primary answer wires `(A_{1, E, u}, A_{2, E, u})`; each `M_{E, u}` pairs `π_E` with the unique `B_{E, u}`; each
  `acc_u^{(t)}` chains distinct prior accumulator wire `acc_u^{(t−1)}` with unique `M_{E_t, u}`; each predicate
  `π_E` (`|E| ≥ 2`) pairs unique `π_{E \ {max E}}` with `v_{max E}`; each MUX uses distinct wire pairs). Thus the
  gate count is exact with zero merges or constant folds, and `verify_reconstruct_small_cases()` confirms exact
  agreement across `D ∈ {3, 5, 7}` and `w ∈ {1, 2, 4}`.
- *Zero single-gate ODC redundancy on honest protocol executions (`rules.md` §5 kind 3):* We prove directly for
  every integer `m` and odd `D` with `3 ≤ D ≤ m/2` (so `m − D ≥ D > r = (D − 1)/2 ≥ 1`) that every gate in
  `Reconstruct` has honest protocol executions `(x, i, z)` ruling out every single-gate replacement in
  `{0, 1, a, ¬a, b, ¬b}` (and no standalone NOT gates exist). Denote by `x^{(T, u)}` the honest database whose
  sole `1`-bit is coefficient `a^u_T = 1` (for a `D`-subset `T ⊆ [m]`), so `f_u(y) = [T ⊆ y]`, and write
  `y_1(E) = z ⊕ 1_E`, `y_2(E) = z ⊕ 1_S ⊕ 1_E`.
  1. *Server-XOR gate `B_{E, u} = A_{1, E, u} ⊕ A_{2, E, u}` (`|E| ≤ r`, `u ∈ [w]`):* Fix `c = u` and any `D`-subset
     `S ⊇ E` (possible since `|E| ≤ r < D`), so `π_E = 1` and flipping `B_{E, u}` always flips the final output `out`.
     Since `m − D ≥ D`, pick any `D`-subset `T_1 ⊆ [m] \ S` (disjoint from `S`). Four honest executions realize all
     four pairs `(A_{1, E, u}, A_{2, E, u}) ∈ {0, 1}^2` with `π_E = 1, c = u`:
     - `(0, 0)`: all-zero database `x = 0`, any `z`.
     - `(1, 0)`: `x = x^{(S, u)}`, `z = 1_S ⊕ 1_E` (`y_1(E) = 1_S ⇒ f_u(y_1) = 1`, `y_2(E) = 0 ⇒ f_u(y_2) = 0`).
     - `(0, 1)`: `x = x^{(S, u)}`, `z = 1_E` (`y_1(E) = 0 ⇒ f_u(y_1) = 0`, `y_2(E) = 1_S ⇒ f_u(y_2) = 1`).
     - `(1, 1)`: `x = x^{(T_1, u)}`, `z = 1_{T_1} ⊕ 1_E` (since `T_1 ∩ S = ∅`, `y_1(E) = 1_{T_1}` and
       `y_2(E) = 1_{T_1 ∪ S}` both contain `T_1`, giving `f_u(y_1) = f_u(y_2) = 1`).
     Because `a ⊕ b` disagrees with every function in `{0, 1, a, ¬a, b, ¬b}` on `{0, 1}^2`, no replacement preserves `out`.
  2. *Masking gate `M_{E, u} = π_E ∧ B_{E, u}` (`1 ≤ |E| ≤ r`, `u ∈ [w]`):* Fix `c = u`, so flipping `M_{E, u}`
     always flips `out`. Four honest executions realize all four pairs `(π_E, B_{E, u}) ∈ {0, 1}^2`:
     - `(1, 0)`: `S ⊇ E`, `x = 0`, any `z`.
     - `(1, 1)`: `S ⊇ E`, `x = x^{(S, u)}`, `z = 1_E` (`y_1(E) = 0, y_2(E) = 1_S ⇒ B_{E, u} = 1`).
     - `(0, 0)`: any `S ⊉ E` (possible since `|E| ≥ 1` and `m − 1 ≥ D`), `x = 0`, any `z`.
     - `(0, 1)`: any `S ⊉ E` (so `π_E = 0`), `x = x^{(S, u)}`, `z = 1_E` (`y_1(E) = 0 ⇒ f_u = 0`,
       `y_2(E) = 1_S ⇒ f_u = 1`, so `B_{E, u} = 1`!).
     All four pairs occur on honest executions, ruling out all six replacements `{0, 1, π_E, ¬π_E, B_{E, u}, ¬B_{E, u}}`.
  3. *Accumulator gate `acc_u^{(t)} = acc_u^{(t−1)} ⊕ M_{E_t, u}` (`1 ≤ t ≤ V(m, r) − 1`, `u ∈ [w]`):* Fix `c = u`
     and any `D`-subset `S ⊇ E_t` (so `π_{E_t} = 1` and flipping `acc_u^{(t)}` always flips `out`). Four honest
     executions realize all four pairs `(acc_u^{(t−1)}, M_{E_t, u}) ∈ {0, 1}^2`:
     - `(0, 0)`: `x = 0`, any `z`.
     - `(0, 1)`: `x = x^{(S, u)}`, `z = 1_{E_t}`. For `j = t`, `y_1(E_t) = 0` and `y_2(E_t) = 1_S` give `M_{E_t, u} = 1`.
       For every `j < t` with `E_j ⊆ S`, `E_j ≠ E_t` implies `1 ≤ |E_t △ E_j| ≤ |E_t| + |E_j| ≤ 2r < D`, so
       `|y_1(E_j)| = |E_t △ E_j| < D` and `|y_2(E_j)| = D − |E_t △ E_j| < D`; hence `f_u(y_1) = f_u(y_2) = 0` and
       `M_{E_j, u} = 0` for all `j < t`, giving `acc_u^{(t−1)} = 0`.
     - `(1, 0)`: `x = x^{(S, u)}`, `z = 0`. For `E_0 = ∅`, `y_1(∅) = 0, y_2(∅) = 1_S` gives `B_{∅, u} = 1`. For every
       `j ≥ 1` with `E_j ⊆ S`, `1 ≤ |E_j| ≤ r < D` implies `|y_1(E_j)| = |E_j| < D` and
       `|y_2(E_j)| = D − |E_j| < D`, so `M_{E_j, u} = 0` for all `j ≥ 1` (including `j = t`), giving
       `acc_u^{(t−1)} = 1, M_{E_t, u} = 0`.
     - `(1, 1)`: pick any subset `K_2 ⊆ [m] \ S` of size `|K_2| = |E_t|` (exists since `m − D ≥ D > r ≥ |E_t|`), put
       `T_2 = (S \ E_t) ∪ K_2` (`|T_2| = D`), and take `x = x^{(T_2, u)}`, `z = 1_{E_t} ∪ 1_{K_2}`. For every
       `E_j ⊆ S` (`|E_j| ≤ r`), `y_1(E_j) = (E_t △ E_j) ∪ K_2` intersects `S \ E_t` in `E_j \ E_t` of size
       `≤ |E_j| ≤ r < r + 1 ≤ D − |E_t| = |S \ E_t|`, so `T_2 ⊈ y_1(E_j)` (`f_u(y_1) = 0`). Meanwhile
       `y_2(E_j) = (S \ (E_t △ E_j)) ∪ K_2` contains `K_2`, and contains `S \ E_t` iff `(E_t △ E_j) ∩ (S \ E_t) = ∅`,
       i.e., iff `E_j ⊆ E_t`. Therefore `M_{E_j, u} = [E_j ⊆ E_t]` for all `j ≤ t`. Because subsets are ordered by
       increasing cardinality, every proper subset `E_j ⊊ E_t` appears strictly before index `t`, and there are
       `2^{|E_t|} − 1 ≡ 1 (mod 2)` such proper subsets (since `|E_t| ≥ 1`). Hence `acc_u^{(t−1)} = 1` and
       `M_{E_t, u} = 1`.
     All four pairs occur on honest executions, ruling out all six replacements.
  4. *Predicate gate `π_E = π_{E'} ∧ v_q` (`2 ≤ |E| ≤ r`, `q = max E`, `E' = E \ {q}`):* Fix `c = 0`. All four
     values `(π_{E'}, v_q) ∈ {0, 1}^2` occur on valid `D`-subsets `S ∈ C([m], D)`: `(1, 1)` via `S ⊇ E` (`|E| < D`);
     `(1, 0)` via `S ⊇ E', q ∉ S` (`|E'| < D ≤ m − 1`); `(0, 1)` via `S ∋ q, E' ⊈ S` (`|E'| ≥ 1, m − 1 ≥ D`);
     and `(0, 0)` via `S ∌ q, E' ⊈ S` (`m − 2 ≥ 2D − 2 ≥ D` for `D ≥ 3`). On each of these four `S`, taking
     `x = x^{(S, 0)}` and `z = 1_E` gives `y_1(E) = 0` (`f_0 = 0`) and `y_2(E) = 1_S` (`f_0 = 1`), so `B_{E, 0} = 1`
     unconditionally and flipping `π_E` flips `M_{E, 0} = π_E ∧ 1` and `out`. All six replacements are ruled out.
  5. *Multiplexer tree `M(w, 1)` (`3·(w − 1)` gates):* Because the `w` copies `u ∈ [w]` have independent database
     slices `a^u`, setting `z = 0` and choosing `a^u_S ∈ {0, 1}` independently for each `u ∈ [w]` (all other
     coefficients `0`) makes `acc^{(V(m,r)−1)}_u = a^u_S` realize all `2^w` bit vectors on honest executions,
     independently of `c ∈ [w]`. Because `M(w, 1)` is ODC-irredundant over `{0, 1}^w × [w]`, every gate in `M(w, 1)`
     is irredundant on honest executions.

  In addition, `verify_reconstruct_small_cases()` mechanically verifies witnesses (1)–(3) on `(6, 3)`, `(8, 3)`, and
  `(10, 5)` inside `costs.small_case_test()`.

*Check at smallest parameters (`m = 6, D = 3, r = 1`):* `V(6, 1) = 7`, `Σ_{s=2..1} = 0`, `G_R(6, 3, w=1) = 0 + 1·(21 − 2) + 0 = 19`
(`1` XOR for `E = ∅`, `6 × 3 = 18` gates for the 6 singletons: `1 + 18 = 19`). At `w = 32768`, `G_R(6, 3, 32768) =
32768 · 19 + 3 · 32767 = 720,893`.

## 5. The cost theorem and headline direct sum at `n = 10^10`

Collecting §4, both servers `j ∈ {1, 2}` are identical with:

    n0    = w·C(m, D),
    S_j   = w·2^m,
    R_j   = B_j = V(m, r),
    U_j   = w·V(m, r),
    G_A,j = m,
    G_P,j = w·Z(m, D),
    C_q,j = m,
    C_a,j = w·V(m, r),
    G_Q   = Q(m, D),
    G_R   = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1),

with `ε_c = ε_p = 0` (`perfect`). `costs.py` evaluates exactly these expressions in `point(m, D)`.

### Exact derivation of the headline direct sum (`8 × m26D3 + 2 × m30D5`) at `n = 10^10`

Instantiate the theorem at two valid parameter pairs (`D` odd, `3 ≤ D ≤ m/2`):

- **Part `X = m26D3` (`m = 26, D = 3, r = 1`):**
  - `C(26, 3) = 2,600`, so `n_X = 32,768 · 2,600 = 85,196,800`.
  - `V(26, 1) = 1 + 26 = 27`, `Z(26, 3) = 201,317,736`.
  - `S_X = 32,768 · 2^{26} = 2,199,023,255,552` (already block-aligned: `\bar S_X = S_X`).
  - `R_X = B_X = 27`, `U_X = C_{a,X} = 32,768 · 27 = 884,736`, `G_{A,X} = C_{q,X} = 26`.
  - `G_{P,X} = 32,768 · 201,317,736 = 6,596,779,573,248`.
  - `G_{Q,X} = Q(26, 3) = 811`.
  - `G_{R,X} = 0 + 32,768 · (3·27 − 2) + 3·32,767 = 2,588,672 + 98,301 = 2,686,973`.

- **Part `Y = m30D5` (`m = 30, D = 5, r = 2`):**
  - `C(30, 5) = 142,506`, so `n_Y = 32,768 · 142,506 = 4,669,636,608`.
  - `V(30, 2) = 1 + 30 + 435 = 466`, `Z(30, 5) = 5,367,836,935`.
  - `S_Y = 32,768 · 2^{30} = 35,184,372,088,832` (block-aligned: `\bar S_Y = S_Y`).
  - `R_Y = B_Y = 466`, `U_Y = C_{a,Y} = 32,768 · 466 = 15,269,888`, `G_{A,Y} = C_{q,Y} = 30`.
  - `G_{P,Y} = 32,768 · 5,367,836,935 = 175,893,280,686,080`.
  - `G_{Q,Y} = Q(30, 5) = 2,366`.
  - `G_{R,Y} = 435 + 32,768 · (3·466 − 2) + 3·32,767 = 435 + 45,744,128 + 98,301 = 45,842,864`.

- **Direct sum `(X = m26D3, a = 8, Y = m30D5, b = 2)` per `rules.md` §5.3:**
  - Coverage: `8·n_X + 2·n_Y = 681,574,400 + 9,339,273,216 = 10,020,847,616 ≥ 10^{10}`.
  - Errors: `ε_c = max(0, 0) = 0`, `ε_p = 0 + 0 = 0` (both `perfect`).
  - Storage: `S = 8·S_X + 2·S_Y = 17,592,186,044,416 + 70,368,744,177,664 = 87,960,930,222,080`, satisfying
    `5·10^9 ≤ S ≤ 10^{14}`.
  - Server work: `R = 8·27 + 2·466 = 216 + 932 = 1,148`, `G_A = 8·26 + 2·30 = 268`, so
    `W = 32,768 · 1,148 + 268 = 37,617,664 + 268 = 37,617,932`.
  - Communication: `C_q = 26 + 30 = 56`, `C_a = 8·884,736 + 2·15,269,888 = 37,617,664`, so `C = 37,617,720`.
  - Preprocessing: `G_P = 8·6,596,779,573,248 + 2·175,893,280,686,080 = 404,560,797,958,144`, so
    `P = S + G_P = 492,521,728,180,224`.
  - Client work (using `reference_circuits.py` exact values `D(10^{10}, n_X) = 200`, `E(10^{10}, 8·n_X) = 25`,
    `D(10^{10}, n_Y) = 98`):
    - `Sel(m26D3, 8) = min(2,686,973 + 6·7·884,736,\; 8·2,686,973 + 3·7) = min(39,845,885,\; 21,495,805) = 21,495,805`.
    - `Sel(m30D5, 2) = min(45,842,864 + 6·1·15,269,888,\; 2·45,842,864 + 3·1) = min(137,462,192,\; 91,685,731) = 91,685,731`.
    - `L = 811 + 2,366 + 200 + 25 + 98 + 21,495,805 + 91,685,731 + 3 = 113,185,039`.

## 6. Native points and nominated direct sums

`costs.py` declares 14 native instances `(m, D)` targeting the `n = 10^10` Pareto frontier from `S ≤ 4n` up to
`S ≤ 10^14`:

    (7,3) (16,5) (20,7) (21,5) (24,5) (24,7) (25,3) (25,5) (26,3) (26,5) (27,5) (28,5) (29,5) (30,5)

and nominates 4 direct sums (`≤ 8` per §5.3) at `n = 10^10`:
- `8 × m26D3 + 2 × m30D5` (headline: `W = 37,617,932`, `S = 87,960,930,222,080`, `C = 37,617,720`, `L = 113,185,039`, `P = 492,521,728,180,224`)
- `1 × m21D5 + 2 × m30D5` (`W = 38,142,033`, `S = 70,437,463,654,400`, `C = 38,142,003`, `L = 114,529,185`, `P = 422,563,051,929,600`)
- `2 × m28D5 + 1 × m29D5` (`W = 40,960,085`, `S = 35,184,372,088,832`, `C = 40,960,057`, `L = 122,984,084`, `P = 211,042,093,760,512` — strictly dominates starter on all five axes)
- `1 × m24D5 + 4 × m26D5` (`W = 56,000,640`, `S = 9,345,848,836,096`, `C = 56,000,562`, `L = 168,170,734`, `P = 56,011,165,433,856`)

## 7. Relation to published work

- **Source.** The underlying finite-difference protocol is Henzinger and Ragavan, *Two-Server Private Information
  Retrieval in Sublinear Time and Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008), Construction 3.1 / Theorem
  3.8 for odd `D` over F₂ with truth-table storage, and builds on the challenge starter's 4 KiB block layout and
  uniform ODC-clean unranking circuit (`build_unrank`).
- **What is new here.**
  1. **XOR-first client reconstruction (`fd-xorfirst-4KiB`):** exploiting the fact that both servers' `E`-th blocks
     share the identical predicate `π_E = [E ⊆ S]`, XORing `A_{1, E} ⊕ A_{2, E}` before masking with `π_E` removes
     `w·(V(m, r) − 1)` gates (~25% of `G_R`) with zero change to server costs, proven exact and §5 ODC-irredundant
     with explicit circuit construction and verification in `costs.py`.
  2. **Heterogeneous degree-3 / degree-5 direct-sum optimization at `n = 10^10`:** pairing two copies of `m30D5`
     (`93.4%` of the database) with eight copies of `m26D3` (covering the remaining `6.6%` at only `27` reads per
     copy instead of a full third degree-5 table) lowers server work `W` by **12.23%** (`37,617,932` vs
     `42,860,631`), communication `C` by **12.23%**, and client work `L` by **33.98%** (`113,185,039` vs
     `171,445,757`) at `n = 10^10`.
