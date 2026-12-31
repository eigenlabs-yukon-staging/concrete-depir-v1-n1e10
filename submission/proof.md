# Balanced Parity-Split Subset-XOR Two-Server PIR (`parity-xor`) at n = 10^10

> Written against `rules.md` revision 6.4, sections 2 to 8. Partitioning a database into two equal halves of `g`
> equal blocks (`g ∈ {3, 4}`) and assigning even-weight vs. odd-weight subset XORs symmetrically across the two
> servers gives a two-server PIR scheme with `S = ((2^g − 1) / (2g)) · n_0` and `W ≈ n_0 / g` (`G_A,j = 2g − 3`
> address-clamping gates per server). At `n = 10^{10}` (`g = 4`), `1 × g4q15 + 5,381 × g4q0` achieves
> `W = 2,500,159,774` at `S = 18,750,996,480` (`1.8751n ≤ 2n`). Every cost below is an exact closed form for the
> circuits described.

Notation. `w = 32768` (one 4 KiB block). `[k] = {0, …, k − 1}`. All bit arithmetic is over F₂: `⊕` is XOR, `∧` is
AND, `∨` is OR.

## 0. The theorem

**Theorem.** For every `g ∈ {3, 4}` and every integer `q ≥ 0`, put `B_sz = 2^q · w` and `n_0 = 2·g·B_sz`. There is
a two-server PIR scheme for databases of `n_0` bits, with perfect correctness (`ε_c = 0`) and perfect one-server
privacy (`ε_p = 0`), whose circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value (`g ∈ {3, 4}`, `q ≥ 0`) |
|---|---|
| `S_j` (bits stored) | `(2^g − 1) · B_sz` |
| `R_j` (read nodes) | `2^{q + 1}` |
| `B_j` (distinct blocks read) | `2^{q + 1}` |
| `U_j` (distinct stored bits used) | `2 · B_sz` |
| `G_A,j` (answer gates) | `2g − 3` |
| `G_P,j` (preprocessing gates) | `5 · B_sz` (`g = 3`), `13 · B_sz` (`g = 4`) |
| `C_q,j`, `C_a,j` (message lengths) | `2(g − 1)`, `2 · B_sz` |

and, for the client,

    G_Q = 9  (if g = 3),    15  (if g = 4),
    G_R = 12 · B_sz + 2g − 5.

Hence the scored costs of a native point are

    W = 2 · B_sz + (2g − 3),
    S = (2^g − 1) · B_sz,
    C = 2 · B_sz + 2(g − 1),
    L = 12 · B_sz + 2g − 5 + G_Q,
    P = (2^g − 1 + c_P(g)) · B_sz    (where c_P(3) = 5, c_P(4) = 13),

with error bounds `ε_c = ε_p = 0` (`perfect`).

**Corollary (Headline direct-sum candidate `1 × g4q15 + 5,381 × g4q0` at `n = 10^10`, `S ≤ 2n`).** Applying
`rules.md` §5.3 (`direct_sum`) with `a = 1` copy of `g4q15` (`g = 4, q = 15`, `n_X = 8,589,934,592`) and
`b = 5,381` copies of `g4q0` (`g = 4, q = 0`, `n_Y = 262,144`) gives `n_X + 5,381·n_Y = 10,000,531,456 ≥ 10^{10}`,
satisfies `5·10^9 ≤ S ≤ 2·10^{10} ≤ 10^{14}`, has perfect correctness and perfect privacy, and achieves exact
scored costs:

    W = 2,500,159,774,
    S = 18,750,996,480,
    C = 2,500,132,876,
    L = 15,000,797,224,
    P = 35,001,860,096.

## 1. The scheme

**Index.** The index `i ∈ [n_0]` arrives as `ℓ = ⌈log₂(2·g·2^q·w)⌉ = q + 18` binary wires (LSB first; since
`g ∈ {3, 4}`, `⌈log₂ g⌉ = 2`). Because `B_sz = 2^{q + 15}` is a power of two, writing
`i = offset + B_sz · (half + 2 · blk)` with `offset ∈ [B_sz]`, `half ∈ {0, 1}`, `blk ∈ [g]` splits `i` by pure
wiring (`0` gates):
- `offset = i[0 .. q + 14]`, `half = i[q + 15]`, `blk = (i[q + 16], i[q + 17])`.

**Database partition.** Partition `x ∈ {0, 1}^{n_0}` into two equal halves `H^{(0)} = (A_0, …, A_{g−1})` (`half = 0`)
and `H^{(1)} = (B_0, …, B_{g−1})` (`half = 1`), where each block `A_t, B_t ∈ {0, 1}^{B_sz}` holds `B_sz = 2^q · w`
bits (`2^q` aligned 4 KiB blocks), with bit `offset` of block `blk` in half `half` sitting at database position
`offset + B_sz · (half + 2 · blk)`.

**Parity-vector encoding.** Let `k = g − 1` (`k = 2` for `g = 3`; `k = 3` for `g = 4`). Every `k`-bit prefix
`c = (c_0, …, c_{k−1}) ∈ {0, 1}^k` uniquely encodes:
- an **even-weight** vector `even(c) = (c_0, …, c_{k−1}, c_0 ⊕ … ⊕ c_{k−1}) ∈ {0, 1}^g` (`even(c) = 0^g` iff
  `c = 0^k`), and
- an **odd-weight** vector `odd(c) = (c_0, …, c_{k−1}, 1 ⊕ c_0 ⊕ … ⊕ c_{k−1}) ∈ {0, 1}^g` (always non-zero).

For any target block `blk ∈ [g]`, define `flip(blk) ∈ {0, 1}^k` to be the `blk`-th standard basis vector `e_{blk}`
if `blk < k`, and `0^k` if `blk = k = g − 1`. Then for every `c ∈ {0, 1}^k` and every `blk ∈ [g]`:

    even(c) ⊕ e_{blk} = odd(c ⊕ flip(blk)),      odd(c) ⊕ e_{blk} = even(c ⊕ flip(blk)).

**Stored structure and layout (symmetric across servers).**
- **Server 1** stores `(odd_table(H^{(1)}), even_table(H^{(0)}))`:
  - Region 0 (blocks `[0, 2^k · 2^q)`): for each `v ∈ [2^k]`, the `2^q` blocks `[v·2^q, (v + 1)·2^q)` store the
    odd-weight subset XOR `⊕_{t : odd(v)_t = 1} B_t` of half `H^{(1)}`.
  - Region 1 (blocks `[2^k · 2^q, (2^{k+1} − 1) · 2^q)`): for each `r ∈ [2^k − 1]`, the `2^q` blocks
    `[(2^k + r)·2^q, (2^k + r + 1)·2^q)` store the non-empty even-weight subset XOR `⊕_{t : even(u)_t = 1} A_t` of
    half `H^{(0)}`, where `r = 0` stores `u = 1^k` (`(1, …, 1)`) and each `r ∈ {1, …, 2^k − 2}` stores `u = r`.
- **Server 2** stores the exact mirror layout `(odd_table(H^{(0)}), even_table(H^{(1)}))` (Region 0 holds odd-weight
  subsets of `H^{(0)}`; Region 1 holds non-empty even-weight subsets of `H^{(1)}`).

Thus both servers store exact `S_j = (2^k + (2^k − 1)) · B_sz = (2^g − 1) · B_sz` bits (`(2^g − 1) · 2^q` aligned
4 KiB blocks), with zero all-zero blocks stored.

**Query.** Using `2k = 2(g − 1)` independent uniform coins `(u, v) ∈ {0, 1}^k × {0, 1}^k`:
- Client sends `q_1 = (u, v)` to Server 1 (free wiring).
- Client computes `q_{2, H0} = u ⊕ ((¬half) ∧ flip(blk))` and `q_{2, H1} = v ⊕ (half ∧ flip(blk))`, and sends
  `q_2 = (q_{2, H0}, q_{2, H1})` to Server 2.
- Client retains `(offset, half, u, q_{2, H1})` as client state.

**Answer.**
- Server 1 receives `q_1 = (u, v)`. For Region 0 (`H^{(1)}`, odd), it reads the `2^q` blocks at addresses
  `(0, v, t)` for `t ∈ [2^q]` (`0` address gates). For Region 1 (`H^{(0)}`, even), it clamps `u` via `AnswerClamp`:
  `r = 0^k` if `u = 1^k`, else `r = u` (`2g − 3` gates), and reads the `2^q` blocks at addresses `(1, r, t)` for
  `t ∈ [2^q]` (note that when `u = 0^k`, `r = 0^k ∈ [0, 2^k − 1)` is a valid in-range address; the client masks out
  the resulting bit in `Reconstruct`). Server 1 outputs `a_1 = (a_{1, H0} ‖ a_{1, H1}) ∈ {0, 1}^{2·B_sz}`.
- Server 2 receives `q_2 = (q_{2, H0}, q_{2, H1})`, reads Region 0 (`H^{(0)}`, odd) at `(0, q_{2, H0}, t)` and
  Region 1 (`H^{(1)}`, even) at `(1, clamp(q_{2, H1}), t)` (`2g − 3` gates), and outputs
  `a_2 = (a_{2, H0} ‖ a_{2, H1}) ∈ {0, 1}^{2·B_sz}`.

**Reconstruct.** Using `M(2·B_sz, 1)` on selector `(offset, half)`, the client selects `b_1 = a_1[half, offset]`
and `b_2 = a_2[half, offset]`, computes `nz_1 = ⋁_{j=0}^{k−1} u_j`, `nz_2 = ⋁_{j=0}^{k−1} q_{2, H1, j}`,
`m_1 = half ∨ nz_1`, `m_2 = (¬half) ∨ nz_2`, and outputs `out = (m_1 ∧ b_1) ⊕ (m_2 ∧ b_2)`.

## 2. Correctness

Fix any database `x ∈ {0, 1}^{n_0}`, any index `i = (offset, half, blk)`, and any coins `(u, v) ∈ {0, 1}^{2k}`:
- **Case `half = 0` (`H^{(0)}`, target `A_{blk}[offset]`):** Then `m_1 = nz_1 = [u ≠ 0^k]`, `m_2 = 1`,
  `q_{2, H0} = u ⊕ flip(blk)`, `b_2 = (⊕_{t : odd(u ⊕ flip(blk))_t = 1} A_t)[offset]`, and
  - if `u ≠ 0^k`, `m_1 = 1` and `b_1 = (⊕_{t : even(u)_t = 1} A_t)[offset]`;
  - if `u = 0^k`, `m_1 = 0` so `m_1 ∧ b_1 = 0 = (⊕_{t : even(0^k)_t = 1} A_t)[offset]`.
  In both subcases, `out = (⊕_{t : even(u)_t = 1} A_t ⊕ ⊕_{t : odd(u ⊕ flip(blk))_t = 1} A_t)[offset] = A_{blk}[offset]`
  since `even(u) ⊕ odd(u ⊕ flip(blk)) = e_{blk}`.
- **Case `half = 1` (`H^{(1)}`, target `B_{blk}[offset]`):** Symmetrically, `m_1 = 1`, `m_2 = nz_2 = [q_{2, H1} ≠ 0^k]`,
  `b_1 = (⊕_{t : odd(v)_t = 1} B_t)[offset]`, `q_{2, H1} = v ⊕ flip(blk)`, and
  `m_2 ∧ b_2 = (⊕_{t : even(v ⊕ flip(blk))_t = 1} B_t)[offset]`, giving `out = B_{blk}[offset]` since
  `odd(v) ⊕ even(v ⊕ flip(blk)) = e_{blk}`.

Thus `out = x_i` on every database, index, and coin string: correctness is **perfect** (`ε_c = 0`). ∎

## 3. Privacy

Server `j`'s stored structure `DS_j` does not depend on `i`, and `Answer_j` uses no server coins. For every fixed
`i = (offset, half, blk)`:
- Server 1 receives `q_1 = (u, v)`, uniform on `{0, 1}^{2k}`.
- Server 2 receives `q_2 = (u, v) ⊕ ((¬half)·flip(blk), half·flip(blk))`, a bijection on `{0, 1}^{2k}` and hence
  uniform on `{0, 1}^{2k}`.

Thus privacy is **perfect** (`ε_p = 0`). ∎

## 4. Circuits, exact gate counts, and global §5 no-padding proof

Every circuit below uses zero standalone NOT gates and zero §5 padding.

### 4.1 Preprocessing: `G_P,j = 5·B_sz` (`g = 3`) or `13·B_sz` (`g = 4`)

Preprocessing acts independently bit-by-bit across the `B_sz` positions (`build_preprocess` in `costs.py`):
- **`g = 3` (`5` XOR gates per bit):** odd table needs `(B_0 ⊕ B_1) ⊕ B_2` (`2` XORs; singletons `B_0, B_1, B_2` are
  free wiring); even table needs `A_0 ⊕ A_1`, `A_0 ⊕ A_2`, `A_1 ⊕ A_2` (`3` XORs). Total `5 · B_sz` gates.
- **`g = 4` (`13` XOR gates per bit):** odd table computes `q_{01} = B_0 ⊕ B_1`, `q_{23} = B_2 ⊕ B_3`, then
  `q_{01} ⊕ B_3`, `q_{23} ⊕ B_0`, `q_{23} ⊕ B_1`, `q_{01} ⊕ B_2` (`6` XORs; singletons `B_0..B_3` free); even table
  computes `p_{01} = A_0 ⊕ A_1`, `p_{23} = A_2 ⊕ A_3`, `p_{01} ⊕ p_{23}`, `A_0 ⊕ A_3`, `A_1 ⊕ A_3`, `A_0 ⊕ A_2`,
  `A_1 ⊕ A_2` (`7` XORs). Total `13 · B_sz` gates.

Every output is a distinct non-empty parity over independent database bits, and every intermediate wire (`q_{01}, q_{23},
B_0 ⊕ B_1`) has a unique linear function on `{0, 1}^{2g}` observable at its outputs; `costs.small_case_test()`
exhaustively verifies `0` global §5 kind-3 non-descendant wire replacements across all `2^{2g}` single-bit inputs.
Every stored block in `DS_j` is read with positive probability (`2^{−k}` for each odd block and each non-zero even
block; `2^{−(k−1)}` for `r = 0`), so zero stored bits are padding (§5 kind 1).

### 4.2 Query: `G_Q = 9` (`g = 3`) or `15` (`g = 4`)

`build_query(g)` computes `flip(blk)` (`k` bits) from `(b_0, b_1)`:
- `g = 3` (`blk ∈ {0, 1, 2}`, so `b_1 = 1 ⇒ b_0 = 0`): `f_0 = ¬b_1 ∧ ¬b_0` (`1` gate), `f_1 = b_0` (`0` gates); then
  `d_{1, j} = ¬h ∧ f_j` (`2` gates), `d_{2, j} = h ∧ f_j` (`2` gates), `q_{2, H0, j} = u_j ⊕ d_{1, j}` (`2` gates),
  `q_{2, H1, j} = v_j ⊕ d_{2, j}` (`2` gates). Total `1 + 2 + 2 + 2 + 2 = 9` gates.
- `g = 4` (`blk ∈ {0, 1, 2, 3}`): `f_0 = ¬b_1 ∧ ¬b_0`, `f_1 = ¬b_1 ∧ b_0`, `f_2 = b_1 ∧ ¬b_0` (`3` gates); then
  `3` gates each for `d_1, d_2, q_{2, H0}, q_{2, H1}`. Total `3 + 3 + 3 + 3 + 3 = 15` gates.

`costs.small_case_test()` exhaustively verifies `0` global §5 kind-3 wire replacements across all `96` valid inputs
(`g = 3`) and all `512` valid inputs (`g = 4`).

### 4.3 Answer: `G_A,j = 2g − 3`, `R_j = B_j = 2^{q + 1}`

`build_answer_clamp(g)` computes `all1 = c_0 ∧ … ∧ c_{k−1}` (`k − 1` AND gates) and `r_j = c_j ∧ ¬all1` (`k` gates
using table `0b0100`, `0` standalone NOTs), totaling `2k − 1 = 2g − 3` gates (`3` for `g = 3`, `5` for `g = 4`).
The `2^q` Region-0 reads have addresses `(0, v, t)` (all `< 2^k · 2^q`) and the `2^q` Region-1 reads have addresses
`(1, r, t)` (since `r ∈ [0, 2^k − 1)`, all lie in `[2^k · 2^q, (2^g − 1)·2^q)`). All `2^{q + 1}` read addresses
are statically distinct (`B_j = R_j = 2^{q + 1}`, `U_j = 2 · B_sz`, zero §5 kind-4 duplicate reads).
`costs.small_case_test()` exhaustively verifies `0` global §5 kind-3 wire replacements in `AnswerClamp` over all
`2^k` inputs for both `g = 3` and `g = 4`.

### 4.4 Reconstruct: `G_R = 12 · B_sz + 2g − 5`

`build_reconstruct(g, B_sz)` computes:
1. Two binary multiplexer trees `b_1 = M(2·B_sz, 1)(a_{1, H0} ‖ a_{1, H1}, (offset, half))` and
   `b_2 = M(2·B_sz, 1)(a_{2, H0} ‖ a_{2, H1}, (offset, half))`: `2 · 3 · (2·B_sz − 1) = 12·B_sz − 6` gates.
2. Non-zero masks `nz_1 = ⋁_{j=0}^{k−1} u_j` (`k − 1 = g − 2` OR gates) and `nz_2 = ⋁_{j=0}^{k−1} q_{2, H1, j}`
   (`g − 2` OR gates).
3. Final half-gated XOR: `m_1 = half ∨ nz_1` (`1` gate), `m_2 = (¬half) ∨ nz_2` (`1` gate, table `0b1011`),
   `out = (m_1 ∧ b_1) ⊕ (m_2 ∧ b_2)` (`3` gates).

Total: `(12·B_sz − 6) + 2(g − 2) + 5 = 12·B_sz + 2g − 5` gates (`0` standalone NOTs).

**Honest-execution irredundancy proof for `Reconstruct` (`rules.md` §5 kind 3).** Fix any `g ∈ {3, 4}`, `q ≥ 0`
(`B_sz = 2^q · w`).
- *Multiplexer trees `M(2·B_sz, 1)` for `b_1` and `b_2`:* Fix coins `u = e_0`, `v = e_0`, and target `blk = g − 1`
  (`flip(blk) = 0^k`, so `q_{2, H0} = e_0` and `q_{2, H1} = e_0 ≠ 0^k`, ensuring `m_1 = m_2 = 1` unconditionally
  for both `half ∈ {0, 1}`). Under `(u, v, blk) = (e_0, e_0, g − 1)`:
  - `a_{1, H0} = A_0 ⊕ A_{g−1}`, `a_{1, H1} = B_0`, `a_{2, H0} = A_0`, `a_{2, H1} = B_0 ⊕ B_{g−1}`.
  Because `(A_0, A_{g−1}, B_0, B_{g−1})` are `4` disjoint vectors of `B_sz` independent database bits, the `2·B_sz`
  inputs to `b_1`'s MUX tree `(A_0 ⊕ A_{g−1} ‖ B_0)` and the `2·B_sz` inputs to `b_2`'s MUX tree
  `(A_0 ‖ B_0 ⊕ B_{g−1})` take ALL `2^{4·B_sz}` joint bit-vectors independently across honest executions, while
  `out = b_1 ⊕ b_2` exposes every flip of `b_1` or `b_2` directly at `out`! By the standard disjoint-subtree
  argument on `M(2·B_sz, 1)`, no gate in either MUX tree can be replaced by `0`, `1`, or any non-descendant wire in
  `Reconstruct`.
- *Top-level masking gates (`nz_1, nz_2, m_1, m_2, m_1 ∧ b_1, m_2 ∧ b_2, out`):* Because `(half, u, q_{2, H1})`
  uniformly and independently range over `{0, 1} × {0, 1}^k × {0, 1}^k` on honest executions while `(b_1, b_2)`
  independently range over `{0, 1}^2` (including when `u = 0^k`, where `b_1 = (⊕_{t : even(1^k)_t = 1} A_t)[offset]`
  varies independently of `b_2 = (⊕_{t : odd(flip(blk))_t = 1} A_t)[offset]`), every partial OR in `nz_1` (`nz_2`)
  is directly observable at `out` when `half = 0` (`half = 1`) and all remaining bits of `u` (`q_{2, H1}`) are `0`
  and `b_1 = 1` (`b_2 = 1`), and each of `m_1, m_2, m_1 ∧ b_1, m_2 ∧ b_2, out` depends on a distinct combination of
  `(half, u, q_{2, H1}, b_1, b_2)`. `costs.small_case_test()` mechanically verifies `0` global §5 kind-3
  non-descendant wire replacements across all gates of `Reconstruct` on `512` honest executions for both `g = 3, 4`
  and `B_sz ∈ {1, 2}`.

## 5. Exact derivation of headline direct sum (`1 × g4q15 + 5,381 × g4q0`) at `n = 10^10`

Instantiate the theorem at `g = 4` (`2g − 3 = 5`, `G_Q = 15`, `c_P(4) = 13`):
- **Part `X = g4q15` (`q = 15`, `B_sz = 2^{30} = 1,073,741,824`):**
  - `n_X = 8 · 2^{30} = 2^{33} = 8,589,934,592`.
  - `S_X = 15 · 2^{30} = 16,106,127,360` (block-aligned), `R_X = B_X = 2^{16} = 65,536`,
    `U_X = C_{a,X} = 2^{31} = 2,147,483,648`, `G_{A,X} = 5`, `G_{P,X} = 13 · 2^{30} = 13,958,643,712`,
    `C_{q,X} = 6`, `G_{Q,X} = 15`, `G_{R,X} = 12 · 2^{30} + 3 = 12,884,901,891`.
- **Part `Y = g4q0` (`q = 0`, `B_sz = 32,768`):**
  - `n_Y = 8 · 32,768 = 2^{18} = 262,144`.
  - `S_Y = 15 · 32,768 = 491,520` (block-aligned), `R_Y = B_Y = 2`, `U_Y = C_{a,Y} = 65,536`, `G_{A,Y} = 5`,
    `G_{P,Y} = 13 · 32,768 = 425,984`, `C_{q,Y} = 6`, `G_{Q,Y} = 15`, `G_{R,Y} = 12 · 32,768 + 3 = 393,219`.

Apply `rules.md` §5.3 (`direct_sum`) with `a = 1`, `b = 5,381`:
- Coverage: `8,589,934,592 + 5,381 · 262,144 = 8,589,934,592 + 1,410,596,864 = 10,000,531,456 ≥ 10^{10}`.
- Storage: `S = 16,106,127,360 + 5,381 · 491,520 = 18,750,996,480` (`1.8751n`, satisfying `5·10^9 ≤ S ≤ 2·10^{10}`).
- Server work: `R = 65,536 + 5,381 · 2 = 76,298`, `G_A = 5 + 5,381 · 5 = 26,910`, so
  `W = 32,768 · 76,298 + 26,910 = 2,500,132,864 + 26,910 = 2,500,159,774`.
- Communication: `C_q = 6 + 6 = 12`, `C_a = 2,147,483,648 + 5,381 · 65,536 = 2,500,132,864`, so `C = 2,500,132,876`.
- Preprocessing: `G_P = 13,958,643,712 + 5,381 · 425,984 = 16,250,863,616`, so `P = S + G_P = 35,001,860,096`.
- Client work (`n_X = 2^{33}` and `n_Y = 2^{18}` are powers of two, so `reference_circuits.py` gives
  `D(10^{10}, n_X) = 0`, `E(10^{10}, n_X) = 1`, `D(10^{10}, n_Y) = 0`):
  - `Sel(g4q15, 1) = 12,884,901,891`.
  - `Sel(g4q0, 5381) = min(393,219 + 6·5,380·65,536,\; 5,381·393,219 + 3·5,380) = min(2,115,895,299,\; 2,115,927,579) = 2,115,895,299`.
  - `L = 15 + 15 + 0 + 1 + 0 + 12,884,901,891 + 2,115,895,299 + 3 = 15,000,797,224`.

## 6. Native points and nominated direct sums

`costs.py` declares 6 native points (`g4q15, g4q0, g4q11, g3q15, g3q12, g3q0`) and nominates the headline direct sum
`1 × g4q15 + 5,381 × g4q0`.

## 7. Relation to published work

- **Source.** Storing subset XORs of a `g`-block database partition for two-server PIR with reduced server work goes
  back to Beimel, Ishai, and Malkin (*Reducing the Servers' Computation in Private Information Retrieval: PIR with
  Preprocessing*, CRYPTO 2000 / J. Cryptology 2004), where both servers store all `2^g` subset XORs
  (`S = (2^g / g) · n`).
- **What is new here.** Exploiting the parity invariant `|z| ≢ |z ⊕ e_{blk}| (mod 2)` to assign even-weight subsets
  to one server and odd-weight subsets to the other — and balancing storage across two halves `H^{(0)}, H^{(1)}` while
  dropping the all-zero even-weight block via a `2g − 3`-gate address clamp and client-side zero masking — cuts
  per-server storage by more than half from `(2^g / g) · n` to `((2^g − 1) / (2g)) · n` (`1.167n` for `g = 3`,
  `1.875n` for `g = 4`). At `n = 10^{10}`, this halves server work in the `S ≤ 2n` regime from `5,000,003,584`
  (`split-db`) down to `2,500,159,774` (`-50.0%`).
