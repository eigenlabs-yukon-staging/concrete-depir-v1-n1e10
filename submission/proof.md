# Block-Partitioned Homogeneous Degree-3 Woodruff–Yekhanin Two-Server PIR (`wy-block-3`) at n = 10^10

> Written against `rules.md` revision 6.4, sections 2 to 8. This submission gives a zero-preprocessing (`G_P,j = 0`,
> `S = P = n_0`), low-communication, low-client-work two-server PIR scheme based on a block-partitioned homogeneous
> degree-3 polynomial over F₂ indexed by the fixed 17-block 3-uniform hypergraph `H_{17,597}` (`B = 17` blocks of
> size `2^t`, `K = 597` block triples). Every cost below is an exact closed form in `t` for all integers `t ≥ 2`.
> `costs.py` evaluates the cost theorem (§5), verifies `Query`, `Answer`, `Reconstruct`, exact global §5 kind-3
> non-descendant existing-wire irredundancy, honest-execution `Reconstruct` witnesses, and end-to-end PIR
> correctness in `small_case_test()`, and lists the headline point `h17k597t8` at `n = 10^10` (§6).

Notation. `w = 32768` (one 4 KiB block). `[k] = {0, …, k − 1}`. All bit arithmetic is over F₂: `⊕` is XOR, `∧` is
AND, `∨` is OR. Let `ALL_TR` be the `C(17, 3) = 680` ordered triples `(b_1, b_2, b_3)` with `0 ≤ b_1 < b_2 < b_3 < 17`
in lexicographic order. Define the fixed 17-block 3-uniform hypergraph `H_{17,597}` (`B = 17`, `K = 597`) by

    CHOSEN[s] = ALL_TR[(259 · s) mod 680],    s ∈ [597].

Since `gcd(259, 680) = 1`, `CHOSEN` consists of `597` distinct triples; every block `p ∈ [17]` has degree `≥ 99`
(`p = 0` appears only as `b_1`; `p = 1` as `b_1, b_2`; `p ∈ [2, 14]` in all three positions `b_1, b_2, b_3`;
`p = 15` as `b_2, b_3`; `p = 16` only as `b_3`), the number of distinct leading pairs `(b_1, b_2)` is `P_+ = 118`,
and the number of distinct trailing pairs `(b_2, b_3)` is `P_- = 117` (so `3·P_+ + P_- = 471`).

Define `Dec_pow2(t)` for integers `t ≥ 1` by `Dec_pow2(1) = 0` and
`Dec_pow2(t) = Dec_pow2(⌊t/2⌋) + Dec_pow2(⌈t/2⌉) + 2^t` for `t ≥ 2`.

## 0. The theorem

**Theorem.** For every integer `t ≥ 2`, let `L_blk = 2^t`, `m = 17·2^t`, and `n_0 = 597·2^{3t}`. There is a
two-server PIR scheme for databases of `n_0` bits, with perfect correctness (`ε_c = 0`) and perfect one-server
privacy (`ε_p = 0`), whose circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `n_0 = 597·2^{3t}` |
| `R_j` (read nodes) | `⌈n_0 / w⌉` |
| `B_j` (distinct blocks read) | `⌈n_0 / w⌉` |
| `U_j` (distinct stored bits used) | `n_0` |
| `G_A,j` (answer gates) | `4·n_0 + 471·2^{2t} − 17·2^t` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j`, `C_a,j` (message lengths) | `m = 17·2^t`, `m = 17·2^t` |

and, for the client,

    G_Q = 2522 + 59·t + 17·(Dec_pow2(t) + 2^{⌊t/2⌋}) + 17·2^t,
    G_R = 3·m − 1 = 51·2^t − 1.

Hence the scored costs of a native point are

    W = w·⌈n_0 / w⌉ + 4·n_0 + 471·2^{2t} − 17·2^t,
    S = n_0,
    C = 2·m = 34·2^t,
    L = 2522 + 59·t + 17·(Dec_pow2(t) + 2^{⌊t/2⌋}) + 68·2^t − 1,
    P = n_0,

with error bounds `ε_c = ε_p = 0` (`perfect`).

**Corollary (Headline padded candidate `h17k597t8` at `n = 10^10`).** Setting `t = 8` (`L_blk = 256`, `m = 4,352`,
`n_0 = 597·2^{24} = 10,015,997,952 ≥ 10^{10}`, `⌈n_0 / w⌉ = 305,664`, `Dec_pow2(8) = 304`, `G_Q = 12,786`,
`G_R = 13,055`) and padding to `n = 10^{10}` per `rules.md` §5.1 satisfies `5·10^9 ≤ S ≤ 10^{14}` (and
`S ≤ 1.1·n`), has perfect correctness and perfect privacy, and achieves exact scored costs:

    W = 50,110,852,864,
    S = 10,015,997,952,
    C = 8,704,
    L = 25,841,
    P = 10,015,997,952.

## 1. The scheme

**Index.** The index `i ∈ [n_0]` arrives as `ℓ = ⌈log₂(597·2^{3t})⌉ = 3t + 10` unsigned binary wires (LSB first).
Because `L_blk = 2^t` is a power of two, writing `i = x_1 + 2^t·(x_2 + 2^t·(x_3 + 2^t·s))` with
`x_1, x_2, x_3 ∈ [2^t]` and `s ∈ [597]` splits the index wires by wiring alone (`0` gates):
- `x_1 = i[0 .. t − 1]`, `x_2 = i[t .. 2t − 1]`, `x_3 = i[2t .. 3t − 1]`, `s = i[3t .. 3t + 9]`.

**Homogeneous degree-3 polynomial.** Partition the `m = 17·2^t` variables `u ∈ {0, 1}^m` into `17` blocks of `2^t`
variables each, writing `u[p, x] = u_{p·2^t + x}` for `p ∈ [17]`, `x ∈ [2^t]`. Write the database bit at index
`i = (x_1, x_2, x_3, s)` as `x[s, x_1, x_2, x_3]`. Define the homogeneous degree-3 multilinear polynomial over F₂:

    F(u) = ⊕_{s=0}^{596} ⊕_{x_1, x_2, x_3 ∈ [2^t]} x[s, x_1, x_2, x_3] · u[b_1(s), x_1] · u[b_2(s), x_2] · u[b_3(s), x_3],

where `(b_1(s), b_2(s), b_3(s)) = CHOSEN[s]` satisfies `b_1(s) < b_2(s) < b_3(s)`.

**Stored structure and layout (both servers identical).** Both servers store the raw database unmodified:
`DS_1 = DS_2 = x ∈ {0, 1}^{n_0}`, with `x[s, x_1, x_2, x_3]` at bit position
`pos(s, x_1, x_2, x_3) = x_1 + 2^t·(x_2 + 2^t·(x_3 + 2^t·s)) ∈ [0, n_0)`. Thus `S_j = n_0`, `G_P,j = 0`, and
block `r ∈ [0, ⌈n_0 / w⌉)` holds bit positions `[r·w, min((r + 1)·w, n_0))`; trailing positions `≥ n_0` in the
last block are not stored (`rules.md` §3).

**Query.** Let `(b_1*, b_2*, b_3*) = CHOSEN[s]` and let `oh ∈ {0, 1}^m` be the weight-3 indicator vector with `1`s
exclusively at positions `q_1* = b_1*·2^t + x_1`, `q_2* = b_2*·2^t + x_2`, and `q_3* = b_3*·2^t + x_3` (distinct
because `b_1* < b_2* < b_3*`). Using `m` independent uniform coins `u ∈ {0, 1}^m`, the client computes `oh` from
`(x_1, x_2, x_3, s)`, sends `q_1 = u` to server 1 and `q_2 = u ⊕ oh` to server 2, and retains `oh` as client state.

**Answer.** Server `j ∈ {1, 2}` receives `q_j ∈ {0, 1}^m`, reads all `R_j = ⌈n_0 / w⌉` blocks of `DS_j` at fixed
constant addresses `0, …, R_j − 1`, and outputs all `m` first partial derivatives of `F` at `q_j`:

    D_j[p, x] = ∂_{u[p, x]} F(q_j),    p ∈ [17],  x ∈ [2^t].

The answer is `a_j = (D_j[0, 0], …, D_j[16, 2^t − 1]) ∈ {0, 1}^m`.

**Reconstruct.** From client state `oh ∈ {0, 1}^m` and answers `a_1, a_2 ∈ {0, 1}^m`, the client outputs

    out = ⊕_{q=0}^{m − 1} (oh[q] ∧ (a_1[q] ⊕ a_2[q])).

## 2. Correctness

Fix any database `x ∈ {0, 1}^{n_0}`, any index `i = (x_1, x_2, x_3, s) ∈ [n_0]` with target triple
`T* = {q_1*, q_2*, q_3*}` (`q_r* = b_r(s)·2^t + x_r`), and any coin string `u ∈ {0, 1}^m`. Because `oh = 1_{T*}`
has ones solely at `q_1*, q_2*, q_3*`, reconstruction computes

    out = (D_1[q_1*] ⊕ D_2[q_1*]) ⊕ (D_1[q_2*] ⊕ D_2[q_2*]) ⊕ (D_1[q_3*] ⊕ D_2[q_3*]).

In `F(u) = ⊕_{T} c_T ∏_{q ∈ T} u_q` (sum over the `n_0` distinct 3-subsets `T` corresponding to `CHOSEN`),
`D_j[q_1*] = ⊕_{T ∋ q_1*} c_T ∏_{q ∈ T \ {q_1*}} q_{j, q}`. Since `q_2 = q_1 ⊕ 1_{T*}` agrees with `q_1` on every
coordinate outside `T*` and flips `q_2*` and `q_3*`, a monomial `T ∋ q_1*` has different evaluation at `q_1` and
`q_2` only if `T \ {q_1*}` intersects `{q_2*, q_3*}`. Expanding over F₂:

    D_1[q_1*] ⊕ D_2[q_1*] = c_{T*} ⊕ (⊕_{r ∉ T*} c_{{q_1*, q_2*, r}} u_r) ⊕ (⊕_{r ∉ T*} c_{{q_1*, q_3*, r}} u_r),
    D_1[q_2*] ⊕ D_2[q_2*] = c_{T*} ⊕ (⊕_{r ∉ T*} c_{{q_1*, q_2*, r}} u_r) ⊕ (⊕_{r ∉ T*} c_{{q_2*, q_3*, r}} u_r),
    D_1[q_3*] ⊕ D_2[q_3*] = c_{T*} ⊕ (⊕_{r ∉ T*} c_{{q_1*, q_3*, r}} u_r) ⊕ (⊕_{r ∉ T*} c_{{q_2*, q_3*, r}} u_r),

where `c_T = 0` for any 3-subset `T` not in `H_{17,597}`. Each of the three pair-line sums appears in exactly two
of the three lines and cancels over F₂, while `c_{T*} = x[s, x_1, x_2, x_3] = x_i` appears three times (`3 ≡ 1 mod 2`).
Hence `out = x_i` on every database, index, and coin assignment: correctness is **perfect** (`ε_c = 0`). ∎

## 3. Privacy

Server `j`'s stored data `DS_j = x` does not depend on `i`, and `Answer_j` is deterministic with no server coins.
For every fixed index `i` (hence fixed `oh ∈ {0, 1}^m`), `q_1 = u` is uniform on `{0, 1}^m` and `q_2 = u ⊕ oh` is a
bijection on `{0, 1}^m` and therefore also uniform on `{0, 1}^m`. Thus for each server `j ∈ {1, 2}`, every database
`x`, and every two indices `i, i'`, the statistical distance between the server's views is `0`: privacy is
**perfect** (`ε_p = 0`). ∎

## 4. Circuits, exact gate counts, and §5 no-padding proof

A gate is any Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (`rules.md`
§3). Every circuit below contains zero standalone NOT gates and zero §5 padding.

### 4.1 Preprocessing: `G_P,j = 0`, `S_j = n_0`

`DS_j = x` directly by wiring (`0` gates, `S_j = P_j = n_0`). Every stored bit feeds `Answer_j` on every execution,
so `U_j = n_0` and zero stored bits are padding (§5 kind 1).

### 4.2 Query: `G_Q = 2522 + 59·t + 17·(Dec_pow2(t) + 2^{⌊t/2⌋}) + 17·2^t`

`build_query(t)` decomposes `i` into `(x_1, x_2, x_3, s)` by wiring (`0` gates) and consists of four stages:

1. **Fixed 17-block selector `S_{17,597}` (`2,522` gates, independent of `t`):**
   - `build_onehot_lits(c, s_w, 597)` decodes the 10-bit rank `s ∈ [0, 597)` (`597 = 512 + 85`) by decoding
     `low = Dec_pow2(9)` once on `s_w[0..8]` (`Dec_pow2(9) = Dec_pow2(4) + Dec_pow2(5) + 512 = 24 + 48 + 512 = 584`
     gates) and gating only the `85` overlapping indices `j ∈ [0, 85)` with `¬s_9` and `s_9` (`2·85 = 170` gates,
     total `754` gates, zero standalone NOTs), reusing `low[j]` directly for `j ∈ [85, 512)`.
   - For each block `p ∈ [17]` and slot `σ ∈ {0, 1, 2}`, balanced two-input OR trees (`_or_tree`) combine the
     `oh_s[idx]` wires whose triple `CHOSEN[idx]` has block `p` in slot `σ`, producing mutually exclusive slot
     indicators `e_1[p], e_2[p], e_3[p]` (omitting empty slots: `p = 0` has only `e_1[0]`; `p = 1` has `e_1[1], e_2[1]`;
     `p ∈ [2, 14]` have all three; `p = 15` has `e_2[15], e_3[15]`; `p = 16` has only `e_3[16]`).
   - Balanced OR trees combine the non-empty slot indicators of block `p` into `active[p] = [p ∈ CHOSEN[s]]`
     (`0` gates for `p ∈ {0, 16}`, `1` gate for `p ∈ {1, 15}`, `2` gates for `p ∈ [2, 14]`).
   - Exact count of reachable selector gates: `754` (`oh_s`) `+ (3·597 − 45) = 1,746` (`e_1, e_2, e_3` OR trees
     over the `45` non-empty `(slot, p)` groups) `+ 28` (`active` ORs) gives `2,528` tree operations, of which
     `6` two-input `oh_s` pairs occur identically in two distinct `(slot, p)` OR trees and are merged by structural
     DAG memoization in `Circuit.gate`, yielding exactly **`2,522` reachable gates** (verified directly by
     `verify_selector_kind3()` in `costs.py`, independent of `t`).
2. **Coordinate differences and per-block coordinate muxing (`59·t` gates):**
   - Compute pairwise XOR differences once globally: `d_{12}[j] = x_1[j] ⊕ x_2[j]`, `d_{13}[j] = x_1[j] ⊕ x_3[j]`,
     `d_{23}[j] = x_2[j] ⊕ x_3[j]` for `j ∈ [t]` (`3·t` gates).
   - For each block `p ∈ [17]`, form the `t`-bit coordinate `coord[p]` active whenever `active[p] = 1`:
     - `p = 0`: `coord[0] = x_1` (`0` gates).
     - `p = 1`: `coord[1][j] = x_1[j] ⊕ (e_2[1] ∧ d_{12}[j])` (`2·t` gates).
     - `2 ≤ p ≤ 14` (`13` blocks): since `e_1[p], e_2[p], e_3[p]` are mutually exclusive,
       `coord[p][j] = (x_1[j] ⊕ (e_2[p] ∧ d_{12}[j])) ⊕ (e_3[p] ∧ d_{13}[j])` (`4·t` gates per block, `52·t` total).
     - `p = 15`: `coord[15][j] = x_2[j] ⊕ (e_3[15] ∧ d_{23}[j])` (`2·t` gates).
     - `p = 16`: `coord[16] = x_3` (`0` gates).
   - Total coordinate-selection gates: `(3 + 2 + 52 + 2)·t = 59·t`.
3. **17 gated `2^t`-way one-hot decoders (`17·(Dec_pow2(t) + 2^{⌊t/2⌋})` gates):**
   - For each block `p ∈ [17]`, `build_gated_onehot_pow2(c, coord[p], active[p])` splits `coord[p]` into
     `k_L = ⌊t/2⌋` and `k_R = ⌈t/2⌉` bits, decodes `low` (`2^{k_L}` literals, `Dec_pow2(k_L)` gates) and `high`
     (`2^{k_R}` literals, `Dec_pow2(k_R)` gates), gates `low` by `active[p]` via `_and_lit` (`2^{k_L}` gates), and
     forms all `2^t` outputs `_and_lit(hi, lo_g)` (`2^t` gates). All negations from `t = 1` base literals are
     absorbed into 4-bit gate tables (`0` standalone NOTs).
   - Exact count per block: `Dec_pow2(k_L) + Dec_pow2(k_R) + 2^{k_L} + 2^t = Dec_pow2(t) + 2^{⌊t/2⌋}` gates,
     all disjoint across the `17` blocks (distinct `active[p]` / `coord[p]` wires), totaling
     `17·(Dec_pow2(t) + 2^{⌊t/2⌋})` gates.
4. **Coin masking (`17·2^t` gates):** `q_2[q] = coins[q] ⊕ oh[q]` for `q ∈ [m]` (`17·2^t` XOR gates).

Summing stages 1–4 yields the exact closed form `G_Q = 2522 + 59·t + 17·(Dec_pow2(t) + 2^{⌊t/2⌋}) + 17·2^t` for
every `t ≥ 2`, with zero merges between stages and zero standalone NOT gates.

**Global non-descendant existing-wire-replacement irredundancy proof for `Query` (`rules.md` §5 kind 3).**
For any gate `g` on valid input domain `D`, replacing `g` by a constant or any non-descendant wire `w` preserves all
outputs iff `w(x) = g(x)` on the observability set `Obs(g) ⊆ D`.
- *Stage 1 (`S_{17,597}`, `2,522` gates):* Every gate in `S_{17,597}` depends solely on `s ∈ [597]`. Downstream,
  `active[p]` is observable on every `s ∈ [597]` (since `active[p] = ⋁_{x} oh[p, x]`), while `e_2[p]` and `e_3[p]`
  are observable precisely on `{s : active[p](s) = 1}` (by varying `x_1, x_2, x_3` independently across `[2^t]^3`).
  Because `S_{17,597}` is fixed and independent of `t`, `costs.verify_selector_kind3()` exhaustively verifies over
  all `s ∈ [597]` (with this exact observability filter) that **0** of the `2,522` gates agree on `Obs(g)` with
  `0`, `1`, or any non-descendant wire in `S_{17,597}`; and no wire outside `S_{17,597}` can replace a gate inside
  `S_{17,597}` because every non-constant wire outside `S_{17,597}` depends on `(x_1, x_2, x_3)` or `coins` (which
  vary independently of `s`).
- *Stage 2 (`59·t` gates):* Each bit index `j ∈ [t]` is completely independent across `j` (`coord[p][j]` depends only
  on `(x_1[j], x_2[j], x_3[j])` and `s`). For any fixed `p ∈ [1, 15]` and bit `j`:
  - `d_{ab}[j] = x_a[j] ⊕ x_b[j]` depends on both `x_a[j]` and `x_b[j]` (and no other `x` bit) and is directly
    observable at `coord[p][j]` whenever `e_b[p] = 1` (which occurs for every `p`, since every `p ∈ [1, 15]` has
    positive degree in the corresponding slot); no other wire depends on the exact same pair `{x_a[j], x_b[j]}`.
  - Inside `coord[p][j]`: `a = e_2[p] ∧ d_{12}[j]` depends on `(s, x_1[j], x_2[j])` and is observable whenever
    `active[p] = 1` and `e_3[p] = 0` (i.e., `e_1[p] = 1` or `e_2[p] = 1`, both non-empty); `u = x_1[j] ⊕ a` equals
    `x_1[j]` on `e_1[p] = 1` and `x_2[j]` on `e_2[p] = 1`; `b = e_3[p] ∧ d_{13}[j]` depends on `(s, x_1[j], x_3[j])`
    and is observable on all `active[p] = 1`; and `coord[p][j] = u ⊕ b` equals `x_r[j]` on `e_r[p] = 1` (`r = 1, 2, 3`).
    Because `(e_1[p], e_2[p], e_3[p])` are distinct for distinct blocks `p ≠ p'`, no gate in `coord[p][j]` agrees on
    `Obs(g)` with `0`, `1`, or any non-descendant wire of any other block or bit position.
- *Stage 3 (`17` gated `Dec_pow2(t)`):* For any fixed `p ∈ [17]`, on every `s` with `active[p](s) = 1`, `coord[p]`
  ranges uniformly and independently over all `2^t` values of `[2^t]`. Hence inside block `p`'s decoder:
  - Every gate `g` in `low` or `high` computes `[coord[p]_I = a]` (`|I| ≥ 2`) with `Obs(g)` containing all
    `{active[p] = 1} × [2^t]` (distinct support size `2^{t − |I|} ≤ 2^{t−2}` on `[2^t]`, ruling out `{0, 1}`,
    single bits, and all other slice gates).
  - Every gating gate `low_g[u] = active[p] ∧ low[u]` (`u ∈ [2^{k_L}]`) has `Obs(low_g[u]) = D` (all valid inputs,
    since flipping it at `active[p] = 0` turns on `oh[p, hi·2^{k_L} + u]`, and flipping it at `active[p] = 1` flips
    the output matching `high`); it vanishes on `active[p] = 0` and has support size `2^{k_R} ≥ 2` on
    `active[p] = 1`, matching no wire in `low`, `high`, `S_{17,597}`, `coord`, or any other block `p' ≠ p`.
  - Every output gate `oh[p, x]` is itself an output wire (`Obs = D`) with unique support `{active[p] = 1, coord[p] = x}`.
- *Stage 4 (`17·2^t` XORs):* Each `q_2[q] = coins[q] ⊕ oh[q]` is an output wire depending on the unique uniform coin
  `coins[q]` (appearing nowhere else in `Query`) and on the non-constant wire `oh[q]`.

`costs.small_case_test()` mechanically verifies: (i) `verify_selector_kind3()` (`0` violations across all `2,522`
gates of `S_{17,597}`); (ii) `verify_t2_full_query_and_nonselector_kind3()` (exhaustive functional correctness on
all `38,208` valid indices at `t = 2` AND `0` global kind-3 violations for all `220` non-selector gates against all
`2,758` wires); (iii) `verify_gated_dec_kind3(t)` (`0` global kind-3 violations on `build_gated_onehot_pow2` for all
`t ∈ {2, …, 8}`, including headline `t = 8`); and (iv) `7/7` rule-level branches covered (`branch_coverage_report`,
`missing == []`) across `SMALL_CASES = [2, 3, 4]` vs `PARAMS = [8]`.

### 4.3 Answer: `G_A,j = 4·n_0 + 471·2^{2t} − 17·2^t`

Server `j` reads all `R_j = ⌈n_0 / w⌉` blocks at fixed constant addresses `0, 1, …, R_j − 1` (`0` address gates,
`B_j = R_j`, `U_j = n_0`) and factors the `m` partial derivatives `D_j[p, x]` into three stages (`build_answer` in
`costs.py`):

1. **Leading-pair plane contractions `U[b_1, b_2, x_1, x_2]`** for each `(b_1, b_2) ∈ P_+` (`|P_+| = 118`) and
   `(x_1, x_2) ∈ [2^t]^2`:
   `U[b_1, b_2, x_1, x_2] = ⊕_{s : (b_1(s), b_2(s)) = (b_1, b_2)} ⊕_{x_3 ∈ [2^t]} (x[s, x_1, x_2, x_3] ∧ u[b_3(s), x_3])`.
   If `d_+(b_1, b_2) ≥ 1` triples share `(b_1, b_2)`, each `(x_1, x_2)` sums `d_+(b_1, b_2)·2^t ≥ 4` products
   using `2·d_+(b_1, b_2)·2^t − 1` gates. Summing over all `(b_1, b_2) ∈ P_+` (`∑ d_+ = K = 597`) and `(x_1, x_2) ∈ [2^t]^2`:
   `2·K·2^{3t} − P_+·2^{2t} = 2·n_0 − 118·2^{2t}` gates.
2. **Trailing-pair plane contractions `V[b_2, b_3, x_2, x_3]`** for each `(b_2, b_3) ∈ P_-` (`|P_-| = 117`) and
   `(x_2, x_3) ∈ [2^t]^2`:
   `V[b_2, b_3, x_2, x_3] = ⊕_{s : (b_2(s), b_3(s)) = (b_2, b_3)} ⊕_{x_1 ∈ [2^t]} (x[s, x_1, x_2, x_3] ∧ u[b_1(s), x_1])`.
   Summing over all `(b_2, b_3) ∈ P_-` (`∑ d_- = K = 597`) and `(x_2, x_3) ∈ [2^t]^2`:
   `2·K·2^{3t} − P_-·2^{2t} = 2·n_0 − 117·2^{2t}` gates.
3. **Final derivative sums `D_j[p, x_p]`** for every `p ∈ [17]`, `x_p ∈ [2^t]`:
   each `D_j[p, x_p]` sums:
   - `U[p, b_2, x_p, x_2] ∧ u[b_2, x_2]` over all `(p, b_2) ∈ P_+` and `x_2 ∈ [2^t]` (triples with `p` smallest),
   - `U[b_1, p, x_1, x_p] ∧ u[b_1, x_1]` over all `(b_1, p) ∈ P_+` and `x_1 ∈ [2^t]` (triples with `p` middle), and
   - `V[b_2, p, x_2, x_p] ∧ u[b_2, x_2]` over all `(b_2, p) ∈ P_-` and `x_2 ∈ [2^t]` (triples with `p` largest).
   Every triple `s ∈ [597]` containing `p` is counted exactly once. Since every `p ∈ [17]` has degree `≥ 99`, every
   `D_j[p, x_p]` sums at least `2^t ≥ 4` terms. Across all `p ∈ [17]`, the total number of pair-entries summed is
   `P_+ + P_+ + P_- = 2·P_+ + P_- = 353`, each of width `2^t` for each `x_p ∈ [2^t]`, costing
   `2·(2·P_+ + P_-)·2^{2t} − 17·2^t = (4·118 + 2·117)·2^{2t} − 17·2^t = 706·2^{2t} − 17·2^t` gates.

Summing stages 1–3:

    G_A,j = (2·n_0 − 118·2^{2t}) + (2·n_0 − 117·2^{2t}) + (706·2^{2t} − 17·2^t)
          = 4·n_0 + 471·2^{2t} − 17·2^t.

Every gate takes distinct non-constant inputs and computes a distinct multilinear polynomial over the independent
database bits `x` and uniform query bits `q_j` (observable at the corresponding output `D_j[p, x_p]` by setting
a single query bit `u[b, x'] = 1` to expose `U` or `V`), so no gate merges, folds, or is replaceable by a constant
or any non-descendant wire.

*Smallest-parameter hand check (`t = 2`, `L_blk = 4`, `m = 68`, `n_0 = 597·64 = 38,208`):*
`G_A,j = 4(38,208) + 471(16) − 68 = 152,832 + 7,536 − 68 = 160,300`, matching `build_answer` in `costs.small_case_test()`
exactly (`160,300`).

### 4.4 Reconstruct: `G_R = 3·m − 1 = 51·2^t − 1`

`build_reconstruct` computes `d[q] = a_1[q] ⊕ a_2[q]` (`m` XOR gates), `p[q] = oh[q] ∧ d[q]` (`m` AND gates), and
`acc[q] = acc[q − 1] ⊕ p[q]` (`m − 1` XOR gates, `acc[0] = p[0]`), totaling `G_R = 3·m − 1 = 51·2^t − 1` gates
with zero standalone NOT gates.

**Honest-execution irredundancy proof for `Reconstruct` (`rules.md` §5 kind 3).** For every `t ≥ 2` (`2^t ≥ 4`) and
every position `q = p·2^t + x_p ∈ [m]`, pick any triple `tr = (b_1, b_2, b_3) = CHOSEN[s]` containing `p` (exists
since every `p ∈ [17]` has degree `≥ 99`), and let `σ ∈ {0, 1, 2}` be the slot with `b_{σ+1} = p`:
- *Gate `d[q] = a_1[q] ⊕ a_2[q]`:* Set target index `i` to triple `s` with offset `x_p` in slot `σ` and `0` in the
  other two slots (`oh[q] = 1`, so flipping `d[q]` flips `out`). Set coins `u` to `1` solely at the two positions
  `(b_{r+1}, 1)` for `r ∈ {0, 1, 2} \ {σ}` (`1 ≠ 0` since `2^t ≥ 4`). Varying the two independent database bits at
  `(s, x_{alt})` (offset `x_p` in slot `σ`, `1` in the other two slots) and `(s, x_{tgt})` (offset `x_p` in slot `σ`,
  `0` in the other two slots) realizes all four pairs `(a_1[q], a_2[q]) ∈ {0, 1}^2` on honest executions with
  `oh[q] = 1`, and varying single bits on `u = 0` or single-coin `u` separates `d[q]` from all other non-descendant
  wires (in particular from all wires of other coordinates `q' ≠ q`).
- *Gate `p[q] = oh[q] ∧ d[q]`:* Flipping `p[q]` always flips `out`. Set `u = 0` and let `x` have a single potential
  `1` at `(s, x_{tgt})` (offset `x_p` in slot `σ`, `0` in the other two slots). Choosing the queried offset in slot
  `σ` to be `x_p` vs `x_p ⊕ 1` (valid since `2^t ≥ 4`) and choosing bit `x[s, x_{tgt}] ∈ {0, 1}` independently
  realizes all four pairs `(oh[q], d[q]) ∈ {0, 1}^2` on honest executions, while separating `p[q]` from `d[q]` (at
  `oh[q] = 0, d[q] = 1`) and from all other non-descendant wires.
- *Accumulator XOR `acc[q] = acc[q − 1] ⊕ p[q]` (`1 ≤ q ≤ m − 1`):* Flipping `acc[q]` always flips `out`. We realize
  `(acc[q − 1], p[q]) ∈ {(0, 0), (0, 1), (1, 0)}` on honest executions for every `q ≥ 1`:
  - `(0, 0)`: `x = 0`, any `i`, `u = 0`.
  - `(0, 1)`: using `tr = (b_1, b_2, b_3)` containing `p`:
    - If `σ = 0` (`p = b_1`): query `(s, x_p, 0, 0)`, coins `u = e_{(b_2, 1)}`, single database `1` at `(s, x_p, 1, 0)`.
      Then `p[q] = 1` and every `r < q` has `oh[r] = 0`, giving `acc[q − 1] = 0, p[q] = 1`.
    - If `σ = 1` (`p = b_2`): query `(s, 0, x_p, 0)`, coins `u = e_{(b_1, 1)}`, single database `1` at `(s, 1, x_p, 0)`.
      Then `p[(b_1, 0)] = 0` (since the only `1` has offset `1 ≠ 0` in block `b_1`), `p[q] = 1`, and all other
      `r < q` have `oh[r] = 0`, giving `acc[q − 1] = 0, p[q] = 1`.
    - If `σ = 2` (`p = b_3`): query `(s, 0, 0, x_p)`, coins `u = 0`, single database `1` at `(s, 0, 0, x_p)`. Then
      `p[(b_1, 0)] = p[(b_2, 0)] = 1` (both `< q`, cancelling to `1 ⊕ 1 = 0`) and `p[q] = 1`, giving `acc[q − 1] = 0, p[q] = 1`.
  - `(1, 0)`: using the fixed triple `tr_0 = (0, 5, 16) ∈ CHOSEN` (rank `s_0`):
    - If `1 ≤ q ≤ m − 2`: query `(s_0, 0, 0, 2^t − 1)`, coins `u = e_{(5, 1)}`, single database `1` at
      `(s_0, 0, 1, 2^t − 1)`. Then `p[(0, 0)] = 1` (at index `0 < q`), `p[(5, 0)] = 0`, and `(16, 2^t − 1) = m − 1 > q`,
      giving `acc[q − 1] = 1, p[q] = 0`.
    - If `q = m − 1`: query `(s_0, 0, 0, 0)`, coins `u = 0`, single database `1` at `(s_0, 0, 0, 0)`. Then
      `p[(0, 0)] = p[(5, 0)] = p[(16, 0)] = 1` (all `< m − 1`, parity `1`) and `oh[m − 1] = 0`, giving
      `acc[m − 2] = 1, p[m − 1] = 0`.
  Moreover, because `acc[q]` equals `acc[q − 1] ⊕ p[q]` and the `(0, 1)` witness for `q` has `p[q] = 1` with `p[r] = 0`
  for all `r ∈ [q' + 1, q)` (when `σ ∈ {0, 1}`, and for `σ = 2` flipping `x[s, 0, 0, x_p]` flips `p[q]` while `p[r]`
  for `r > q` is `0`), no non-descendant wire in `Reconstruct` agrees with `acc[q]` on all honest executions.

All witnesses above are mechanically verified for every `q ∈ [68]` at `t = 2` inside `costs.small_case_test()`.

## 5. Exact evaluation of headline point `h17k597t8` at `n = 10^10` (`pad`, `rules.md` §5.1)

Set `t = 8` (`L_blk = 2^8 = 256`, `m = 17·256 = 4,352`):
- `n_0 = 597 · 2^{24} = 597 · 16,777,216 = 10,015,997,952 ≥ 10^{10}` (`pad` applies directly with `0` conversion overhead).
- `S = P = n_0 = 10,015,997,952` (satisfies `5·10^9 ≤ S ≤ 10^{14}` and `10·S ≤ 11·10^{10}`).
- `R = B = ⌈10,015,997,952 / 32,768⌉ = 597 · 512 = 305,664` (exact multiple: `32,768 · 305,664 = 10,015,997,952`).
- `G_A = 4(10,015,997,952) + 471(65,536) − 4,352 = 40,063,991,808 + 30,867,456 − 4,352 = 40,094,854,912`.
- `W = 32,768 · 305,664 + 40,094,854,912 = 10,015,997,952 + 40,094,854,912 = 50,110,852,864`.
- `C = 4,352 + 4,352 = 8,704`.
- `Dec_pow2(8)`: `Dec_pow2(2) = 4`, `Dec_pow2(4) = 4 + 4 + 16 = 24`, `Dec_pow2(8) = 24 + 24 + 256 = 304`.
- `G_Q = 2,522 + 59·8 + 17·(304 + 16) + 4,352 = 2,522 + 472 + 5,440 + 4,352 = 12,786`.
- `G_R = 3·4,352 − 1 = 13,055`.
- `L = 12,786 + 13,055 = 25,841`.

## 6. Native points

`costs.py` declares the single headline native point `h17k597t8` (`t = 8`) at `n = 10^{10}`, with no direct sums
nominated.

## 7. Relation to published work

- **Source.** The underlying algebraic protocol is the degree-3 partial-derivative two-server PIR of Woodruff and
  Yekhanin (*A Geometric Approach to Information-Theoretic Private Information Retrieval*, CCC 2005 / SIAM J.
  Comput. 2007), realized here via a homogeneous degree-3 multilinear polynomial over F₂.
- **What is new here.** Compared with the 3D-cube trilinear specialization (`wy-cube-3d`, `b60d0081`), partitioning
  the `m` variables into `B = 17` power-of-two blocks of size `2^t` and indexing the database by `K = 597` triples
  from the 3-uniform hypergraph `H_{17,597}` increases polynomial capacity from `(m/3)^3 = m^3/27` toward
  `C(m, 3) ≈ m^3/6` while preserving zero-gate binary index splitting (`0` `divmod` circuits), a compact `t`-independent
  17-block selector (`2,522` gates) + `17` gated `2^t`-way decoders with `0` global §5 kind-3 wire replacements, and
  three-stage factored server contraction (`4·n_0 + 471·2^{2t} − 17·2^t` gates). At `n = 10^{10}` (`t = 8`), this
  reduces communication `C` from `12,962` to `8,704` bits (`-32.85%`), client work `L` from `33,149` to `25,841`
  gates (`-22.05%`), and `C·L` from `4.297 × 10^8` to `2.249 × 10^8` (`-47.65%`), while keeping `S = P = 1.0016n`.
