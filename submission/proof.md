# K₃ Triangle Pair-Singleton Two-Server PIR (`tri-xor`) at n = 10^10

> Written against `rules.md` revision 6.4, sections 2 to 8. Partitioning a database of `3B` bits (`B = 2^q·w`,
> `w = 32768`) into three aligned parts `(A, B, C)` with Server 1 storing the three pairwise XORs
> `(B ⊕ C, A ⊕ C, A ⊕ B)` and Server 2 storing the three raw parts `(A, B, C)` enables 1-part-per-server
> private retrieval with `S = n_0` (`1.000n`), `W = n_0 / 3` (`G_A,1 = G_A,2 = 0` server gates), perfect
> correctness (`ε_c = 0`), and exact statistical privacy error `ε_p = 2^{-k}` (`k ≥ 128` even, via an exact
> `(5k + 9)`-gate mod-3 trit-adder tree). Combining `101,725` copies of `tri_q0_k128` with `1` copy of
> `split_25600` yields an exact candidate at `n = 10^{10}` with `S = 9,999,987,200 ≤ 1.0n` and
> `W = 3,333,357,568`. Every cost below is an exact closed form.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). All bit arithmetic is over F₂: `⊕` is XOR, `∧` is AND, `∨` is OR.
A trit `v ∈ {0, 1, 2}` is encoded in standard 2-bit unsigned binary LSB-first as `(v_0, v_1) ∈ {(0, 0), (1, 0), (0, 1)}`,
so `v = v_0 + 2·v_1` and `-v mod 3` is obtained by wiring `(v_1, v_0)` (`0` gates).

## 0. The theorem

**Theorem 1 (`tri-xor`).** Let `q ≥ 0` be any integer, put `M = 2^q` and `B = M·w = 2^{q + 15}`, and let `k ≥ 128`
be any even integer. There is a two-server PIR scheme for databases of `n_0 = 3·B = 3·2^q·w` bits, with perfect
correctness (`ε_c = 0`) and exact one-server statistical privacy error `ε_p = 2^{-k}` (declared `kp = k`), whose
circuits have exact per-server quantities:

| Quantity | Server 1 (`j = 1`) | Server 2 (`j = 2`) |
|---|---|---|
| `S_j` (bits stored) | `3·B` | `3·B` |
| `R_j` (read nodes) | `M = 2^q` | `M = 2^q` |
| `B_j` (distinct blocks read) | `M = 2^q` | `M = 2^q` |
| `U_j` (distinct stored bits used) | `B` | `B` |
| `G_A,j` (answer gates) | `0` | `0` |
| `G_P,j` (preprocessing gates) | `3·B` | `0` |
| `C_q,j`, `C_a,j` (message lengths) | `2`, `B` | `2`, `B` |

and exact client gate counts

    G_Q = 5·k + 9,
    G_R = 5·B − 3.

Hence the scored costs of a native point are

    W = B = 2^q·w,
    S = 3·B,
    C = B + 2,
    L = 5·B + 5·k + 6,
    P = 6·B,

with error bounds `ε_c = 0` (`perfect`) and `ε_p = 2^{-k}` (`kp = k`).

**Proposition 2 (`split-db`, self-contained for direct-sum tail).** For every integer `n_0 ≥ 2`, let
`S_1 = ⌈n_0 / 2⌉`, `S_2 = ⌊n_0 / 2⌋`, `R_j = ⌈S_j / w⌉`. Storing `(x_0, …, x_{S_1−1})` on Server 1 and
`(x_{S_1}, …, x_{n_0−1})` on Server 2 with empty queries (`C_q,j = G_Q = 0`), fixed reads `0, …, R_j − 1`
(`G_A,j = G_P,j = 0`, `B_j = R_j`, `U_j = C_a,j = S_j`), and client multiplexer tree `M(n_0, 1)` (`G_R = 3·(n_0 − 1)`)
gives a two-server PIR scheme on `n_0` bits with perfect correctness (`ε_c = 0`) and perfect privacy (`ε_p = 0`).

**Corollary (Headline direct-sum candidate at `n = 10^{10}`, `S ≤ 1.0n`).** Applying `rules.md` §5.3 (`direct_sum`)
with `a = 101,725` copies of `X = tri_q0_k128` (`q = 0, k = 128, n_X = 98,304`, `kc = perfect, kp = 128`) and
`b = 1` copy of `Y = split_25600` (`n_Y = 25,600`, `kc = kp = perfect`) covers
`101,725 · 98,304 + 25,600 = 10,000,000,000 = n` bits exactly, has `ε_c = max(0, 0) = 0` and
`ε_p = 2^{-128} + 0 = 2^{-128} ≤ 2^{-128}`, satisfies `5·10^9 ≤ S = 9,999,987,200 ≤ 10^{10} = 1.0n`, and achieves
exact scored costs:

    W = 3,333,357,568,
    S = 9,999,987,200,
    C = 3,333,337,602,
    L = 16,666,701,848,
    P = 19,999,961,600.

## 1. The scheme (`tri-xor`)

**Index.** Since `n_0 = 3·2^{q + 15}`, the index `i ∈ [0, 3·2^{q + 15})` arrives as `q + 17` unsigned binary wires
`i_0, …, i_{q + 16}` (LSB first). Because `B = 2^{q + 15}` is a power of two:
- The low `q + 15` wires `o = (i_0, …, i_{q + 14})` hold the intra-part offset `i mod B ∈ [0, B)` (`0` gates).
- The top `2` wires `t = (t_0, t_1) = (i_{q + 15}, i_{q + 16})` hold the target part `⌊i / B⌋ ∈ {0, 1, 2}` in
  standard 2-bit binary `{(0, 0), (1, 0), (0, 1)}` (`0` gates; `(1, 1)` never occurs since `i < 3B`).

**Stored structure and layout.** Partition `x ∈ {0, 1}^{3B}` into three contiguous `B`-bit (`M`-block) parts:
`A = (x_0, …, x_{B−1})`, `B_part = (x_B, …, x_{2B−1})`, `C_part = (x_{2B}, …, x_{3B−1})`.
- **Server 1 (`DS_1 ∈ {0, 1}^{3B}`, `3M` aligned 4 KiB blocks):**
  - Blocks `[0, M)` store `P_0 = B_part ⊕ C_part` (missing part `0`).
  - Blocks `[M, 2M)` store `P_1 = A ⊕ C_part` (missing part `1`).
  - Blocks `[2M, 3M)` store `P_2 = A ⊕ B_part` (missing part `2`).
- **Server 2 (`DS_2 ∈ {0, 1}^{3B}`, `3M` aligned 4 KiB blocks):**
  - Blocks `[0, M)` store `Q_0 = A`.
  - Blocks `[M, 2M)` store `Q_1 = B_part`.
  - Blocks `[2M, 3M)` store `Q_2 = C_part`.

**Query.** On index `i` (giving `t = (t_0, t_1)` and `o` by wiring) and `k = 2m` independent uniform coins
`z_0, …, z_{k−1} ∈ {0, 1}`, let `R = Σ_{u=0}^{k−1} z_u·2^u ∈ [0, 2^k)` and `r = R mod 3 ∈ {0, 1, 2}`:
- Compute `r = (r_0, r_1)` via the `k/2`-leaf mod-3 adder tree of §4.2.
- Compute `q_1 = (t − r) mod 3` (`2` bits) and `q_2 = (t + r) mod 3` (`2` bits), and `use_a1 = r_0 ∨ r_1 = [r ≠ 0]`.
- Send `q_1` to Server 1, send `q_2` to Server 2, and retain `(o, use_a1)` as client state.

**Answer.** Server `j ∈ {1, 2}` receives `q_j = (b_0, b_1) ∈ {(0, 0), (1, 0), (0, 1)}` representing
`idx_j = b_0 + 2·b_1 ∈ {0, 1, 2}`. Because `M = 2^q`, the unsigned binary offset `idx_j·M = idx_j·2^q` is formed by
pure wiring (`q` constant zero bits followed by `(b_0, b_1)`, `0` gates!). For each `u ∈ {0, …, M − 1}`, read node `u`
uses computed offset `idx_j·2^q` with hard-wired constant base `+ u`, addressing block `idx_j·M + u ∈ [0, 3M)`.
Server `j` outputs the `M` fetched 4 KiB blocks (`B` bits) as `a_j`.

**Reconstruct.** From `(o, use_a1)` and `(a_1, a_2) ∈ {0, 1}^B × {0, 1}^B`, the client computes
`w_u = a_{2, u} ⊕ (use_a1 ∧ a_{1, u})` for each `u ∈ [B]` and selects `out = w_o` via `M(B, 1)`.

## 2. Correctness

Fix any database `x ∈ {0, 1}^{3B}`, any index `i = t·B + o` (`t ∈ {0, 1, 2}`, `o ∈ [B]`), and any coins
`z ∈ {0, 1}^k` (giving `r = R mod 3 ∈ {0, 1, 2}`). Denote the three parts by `X_0 = A, X_1 = B_part, X_2 = C_part`,
so `P_v = X_{(v+1) mod 3} ⊕ X_{(v+2) mod 3}` and `Q_v = X_v` for every `v ∈ {0, 1, 2}`:
- If `r = 0`: `q_1 = t`, `q_2 = t`, `use_a1 = 0`. Then `a_2 = Q_t = X_t` and `w_u = a_{2, u} ⊕ 0 = X_{t, u}`.
- If `r = 1`: `q_1 = (t + 2) mod 3`, `q_2 = (t + 1) mod 3`, `use_a1 = 1`. Then `a_1 = P_{(t+2) mod 3} = X_t ⊕ X_{(t+1) mod 3}`
  and `a_2 = Q_{(t+1) mod 3} = X_{(t+1) mod 3}`, so `w_u = a_{2, u} ⊕ a_{1, u} = X_{t, u}`.
- If `r = 2`: `q_1 = (t + 1) mod 3`, `q_2 = (t + 2) mod 3`, `use_a1 = 1`. Then `a_1 = P_{(t+1) mod 3} = X_{(t+2) mod 3} ⊕ X_t`
  and `a_2 = Q_{(t+2) mod 3} = X_{(t+2) mod 3}`, so `w_u = a_{2, u} ⊕ a_{1, u} = X_{t, u}`.

In every case `w = X_t`, and `M(B, 1)(w, o)` outputs `w_o = X_{t, o} = x_{t·B + o} = x_i`. Correctness is
**perfect** (`ε_c = 0`). ∎

## 3. Privacy

Server `j`'s data structure `DS_j` is a deterministic function of `x`, independent of `i`, and `Answer_j` uses no
server coins. Thus Server `j`'s statistical distance between views for indices `i` (part `t`) and `i'` (part `t'`)
equals `SD(q_j(t), q_j(t'))`.

Because `k = 2m` is even, `2^k = 4^m ≡ 1 (mod 3)`, so write `2^k = 3·Q + 1` where `Q = (2^k − 1) / 3`. As `R` ranges
uniformly over `{0, 1, …, 3Q}`, the residue `r = R mod 3` takes value `0` exactly `Q + 1` times (`R = 0, 3, …, 3Q`)
and values `1` and `2` exactly `Q` times each:

    Pr[r = 0] = (Q + 1) / 2^k,    Pr[r = 1] = Pr[r = 2] = Q / 2^k.

For every target part `t ∈ {0, 1, 2}`, both `q_1 = (t − r) mod 3` and `q_2 = (t + r) mod 3` satisfy

    Pr[q_j(t) = t] = (Q + 1) / 2^k,    Pr[q_j(t) = (t + 1) mod 3] = Pr[q_j(t) = (t + 2) mod 3] = Q / 2^k.

Therefore:
- If `t = t'`, `SD(q_j(t), q_j(t')) = 0`.
- If `t ≠ t'`, the two distributions differ on exactly two points (`t` and `t'`) by `±1 / 2^k` and agree on the third:

    SD(q_j(t), q_j(t')) = (1/2) · ( |1/2^k| + |−1/2^k| + 0 ) = 1 / 2^k = 2^{-k}.

Hence the worst-case statistical distance over all `(x, i, i')` is **identically `2^{-k}`** (not a loose bound), so
the exact §7 privacy declaration is `kp = k` (valid for all even `k ≥ 128`). ∎

## 4. Circuits, exact gate counts, and §5 no-padding proof

### 4.1 Preprocessing: `G_P,1 = 3·B`, `G_P,2 = 0`

Server 2 stores `x` as `(A, B_part, C_part)` by wiring (`G_P,2 = 0`). Server 1 computes `P_{0, u} = B_{part, u} ⊕ C_{part, u}`,
`P_{1, u} = A_u ⊕ C_{part, u}`, `P_{2, u} = A_u ⊕ B_{part, u}` for each `u ∈ [B]` (`3·B` distinct XOR gates, zero
merges, zero standalone NOTs). Every stored bit of `DS_1` and `DS_2` is read with probability `≥ Q / 2^k > 0` and
feeds `Reconstruct` (`U_j = B`), so zero stored bits are padding (§5 kind 1).

### 4.2 Query: `G_Q = 5·k + 9`

Write `k = 2m` (`m = k / 2 ≥ 64`). Since `4^j ≡ 1 (mod 3)` for every `j ≥ 0`,

    R mod 3 = ( Σ_{j=0}^{m−1} (z_{2j} + 2·z_{2j+1})·4^j ) mod 3 = ( Σ_{j=0}^{m−1} ((z_{2j} + 2·z_{2j+1}) mod 3) ) mod 3.

1. **Leaf trit pairs (`2·m = k` gates):** for each `j ∈ [m]`, the pair `(a, b) = (z_{2j}, z_{2j+1}) ∈ {0, 1}^2` has
   value `a + 2b mod 3` encoded by `u_{j, 0} = a ∧ ¬b` (`1` gate) and `u_{j, 1} = ¬a ∧ b` (`1` gate), mapping
   `(0, 0) ↦ (0, 0)`, `(1, 0) ↦ (1, 0)`, `(0, 1) ↦ (0, 1)`, `(1, 1) ↦ (0, 0)`.
2. **8-gate mod-3 trit adder `add_mod3((x_0, x_1), (y_0, y_1))`:** on valid trits `x, y ∈ {(0, 0), (1, 0), (0, 1)}`:
   - `s_0 = x_0 ⊕ y_0`, `s_1 = x_1 ⊕ y_1`, `p_0 = x_0 ∧ y_0`, `p_1 = x_1 ∧ y_1`,
   - `t_0 = s_0 ∧ ¬s_1`, `t_1 = ¬s_0 ∧ s_1`,
   - `z_0 = t_0 ∨ p_1`, `z_1 = t_1 ∨ p_0`.
   *Correctness:* `(s_0, s_1)` equals `(1, 0)` iff `{x, y} = {0, 1}`, `(0, 1)` iff `{x, y} = {0, 2}`, `(1, 1)` iff
   `{x, y} = {1, 2}` (where `x + y ≡ 0`), and `(0, 0)` iff `x = y`. Thus `t_0 = [{x, y} = {0, 1}]`,
   `p_1 = [x = y = 2]`, so `z_0 = [x + y ≡ 1 (mod 3)]`; symmetrically `t_1 = [{x, y} = {0, 2}]`, `p_0 = [x = y = 1]`,
   so `z_1 = [x + y ≡ 2 (mod 3)]`. Exact `8` gates per cell, zero standalone NOTs.
3. **Balanced reduction tree (`8·(m − 1) = 4k − 8` gates):** combining the `m` leaf trits in pairwise rounds uses
   exact `m − 1` calls to `add_mod3`, yielding `r = (r_0, r_1)`.
4. **Output queries & state flag (`17` gates):**
   - `q_1 = add_mod3((t_0, t_1), (r_1, r_0))` (`8` gates; wiring `(r_1, r_0)` negates `r mod 3`),
   - `q_2 = add_mod3((t_0, t_1), (r_0, r_1))` (`8` gates),
   - `use_a1 = r_0 ∨ r_1` (`1` gate).

Total: `G_Q = k + (4k − 8) + 16 + 1 = 5k + 9` gates (exact, zero merges, zero standalone NOTs).

**Whole-range §5 kind-3 irredundancy proof for `Query(k)` (every even `k ≥ 2`).**
- *Leaf cell `j` (`u_{j, 0} = a ∧ ¬b`, `u_{j, 1} = ¬a ∧ b`):* Fix all other coin pairs to `(0, 0)` and `t = (0, 0)`,
  so `q_2 = r = (u_{j, 0}, u_{j, 1})` directly and every non-descendant wire outside leaf `j` is constant. On the
  three inputs `(a, b) ∈ {(0, 0), (1, 0), (1, 1)}`, `u_{j, 1} = 0` so flipping `u_{j, 0}` changes `q_2` on all three,
  and `u_{j, 0} = (0, 1, 0)` differs from `{0, 1, a, ¬a, b, ¬b, u_{j, 1}, ¬u_{j, 1}}`; by symmetry (`a ↔ b`), `u_{j, 1}`
  is equally irreplaceable.
- *Internal tree cell `add_mod3(x, y)` at node `v` (disjoint coin leaf-sets `L(x)` and `L(y)`):* Fix all coins outside
  `L(x) ∪ L(y)` to `0` and `t = (0, 0)`, so `q_2 = z = (x + y) mod 3` directly while `(x, y)` ranges over all `9`
  pairs in `{0, 1, 2}^2`. Every non-descendant wire outside `v`'s subtree is constant; every wire strictly inside
  `L(x)` depends only on `x`; every wire strictly inside `L(y)` depends only on `y`. Direct inspection of the 9-row
  truth table (mechanically verified in `costs.small_case_test()`) confirms that each of the 8 gates
  `s_0, s_1, p_0, p_1, t_0, t_1, z_0, z_1` is non-constant on its observable pairs, depends non-trivially on **both**
  `x` and `y` on its observable pairs (ruling out every wire in `L(x)` and `L(y)`), and differs from every other
  non-descendant gate (and its negation) inside the same cell.
- *Output cells `q_1 = add_mod3(t, −r)`, `q_2 = add_mod3(t, r)`, and `use_a1 = r_0 ∨ r_1`:* Since `(t, r)` ranges
  independently over `{0, 1, 2}^2`, every wire in the `r`-tree depends only on `r` (ruling it out for all 16 gates of
  `q_1, q_2`). Conversely, `use_a1 = [r ≠ 0]` depends on every coin pair (ruling out all strict subtrees of the
  `r`-tree) and has weight 6 on `{0, 1, 2}^2` (differing from all 8 gates of the root `add_mod3` cell and their
  negations). Cross-cell non-equivalence across `(q_1, q_2, use_a1)` depends only on `(t, r) ∈ {0, 1, 2}^2` and is
  verified exhaustively (`0` global kind-3 violations on `Query(k)` for `k ∈ {2, 4, 6, 8}` in `costs.small_case_test()`).

### 4.3 Answer: `G_A,1 = G_A,2 = 0`, `R_j = B_j = M = 2^q`

Both query wires `b_0, b_1` of `q_j` are non-constant, non-duplicate, and directly feed address bit `q` and bit `q + 1`
of every read node (`rules.md` §5 kind 2). The `M` read nodes address distinct blocks `idx_j·M + 0, …, idx_j·M + M − 1`
(zero static duplicate reads, §5 kind 4), and every bit of all `M` fetched blocks is wired directly to `a_j` (`U_j = C_a,j = B`).

### 4.4 Reconstruct: `G_R = 5·B − 3`

Stage 1 computes `m_u = use_a1 ∧ a_{1, u}` (`B` AND gates) and `w_u = a_{2, u} ⊕ m_u` (`B` XOR gates) for `u ∈ [B]`
(`2·B` gates). Stage 2 selects `w_o` via the complete binary multiplexer tree `M(B, 1)` (`3·(B − 1)` gates, since
`B = 2^{q + 15}` is a power of two). Total: `G_R = 5·B − 3` gates, zero merges, zero standalone NOTs.

**Honest-execution §5 kind-3 irredundancy proof for `Reconstruct`.**
- *Stage 1 (`m_u, w_u` for any `u ∈ [B]`):* Fix index `i = u` (`t = 0, o = u`, so `w_u` directly equals `out`), fix
  all database bits outside coordinate `u` to `0`, and vary `(A_u, B_part,u, C_part,u) ∈ {0, 1}^3` with `r ∈ {0, 1}`.
  Every non-descendant wire outside `{a_{1, u}, a_{2, u}, use_a1, m_u}` depends only on `use_a1` (since `o = u` is
  fixed and all `u' ≠ u` have `a_{1, u'} = a_{2, u'} = 0`). Under `r = 0` (`use_a1 = 0`), `(a_{1, u}, a_{2, u}) = (B_{part, u} ⊕ C_{part, u}, A_u)`
  and under `r = 1` (`use_a1 = 1`), `(a_{1, u}, a_{2, u}) = (A_u ⊕ B_{part, u}, B_{part, u})`, realizing all `8`
  triples `(a_{1, u}, a_{2, u}, use_a1) ∈ {0, 1}^3` on honest executions. Because both `m_u` and `w_u` are observable
  at `out` on all 8 triples and agree with none of `{0, 1, use_a1, ¬use_a1, a_{1, u}, ¬a_{1, u}, a_{2, u}, ¬a_{2, u}}`
  (nor `m_u, ¬m_u` for `w_u`), every Stage-1 gate is irreplaceable.
- *Stage 2 (`M(B, 1)`):* Fixing `r = 0` (`use_a1 = 0`) sets `w = A`, so `(w_0, …, w_{B−1}, o)` ranges over all
  `{0, 1}^B × [B]` on honest executions, where every MUX gate `(d, m, o)` is uniquely determined on disjoint subtrees
  as in Proposition 2 (and verified exhaustively on `B = 2` for global kind-3 irredundancy in `costs.small_case_test()`).

**Proposition 2 (`split-db`) proof summary.** For `n_0 ≥ 2`, `a_1 ‖ a_2 = x` deterministically on every `(x, i)`,
so `M(n_0, 1)(a_1 ‖ a_2, i)` outputs `x_i` (`ε_c = 0`), empty queries leak nothing (`ε_p = 0`), `G_P,j = G_A,j = G_Q = 0`,
and every MUX gate of `M(n_0, 1)` (`3·(n_0 − 1)` gates) pairs two disjoint nonempty index subtrees containing valid
indices `i_A = 2j·2^L < i_B = (2j + 1)·2^L < n_0` selected by the same root path, ruling out every constant and
non-descendant wire replacement on honest executions `(x, i)`.

## 5. Exact evaluation of headline direct sum at `n = 10^{10}` (`rules.md` §5.3)

Take `X = tri_q0_k128` (`q = 0, k = 128, M = 1, B = 32,768, n_X = 98,304`, `S_X,1 = S_X,2 = 98,304`,
`R_X,j = B_X,j = 1`, `U_X,j = C_a,X,j = 32,768`, `G_A,X,j = 0`, `G_P,X,1 = 98,304`, `G_P,X,2 = 0`, `C_q,X,j = 2`,
`G_Q,X = 5·128 + 9 = 649`, `G_R,X = 5·32,768 − 3 = 163,837`, `kc = p, kp = 128`) with `a = 101,725`, and
`Y = split_25600` (`n_Y = 25,600`, `S_Y,j = U_Y,j = C_a,Y,j = 12,800`, `R_Y,j = B_Y,j = 1`, `G_A,Y,j = G_P,Y,j = C_q,Y,j = G_Q,Y = 0`,
`G_R,Y = 3·25,599 = 76,797`, `kc = p, kp = p`) with `b = 1`:
- Coverage: `101,725 · 98,304 + 25,600 = 9,999,974,400 + 25,600 = 10,000,000,000 = n`.
- Alignment: `98,304 = 3·w`, so `align_up(S_X,j) = 98,304` (zero alignment gap).
- Per-server totals:
  - `S_1 = S_2 = 101,725 · 98,304 + 12,800 = 9,999,987,200` (`0.999999n ≤ 1.0n`),
  - `R_1 = R_2 = 101,725 · 1 + 1 = 101,726`, `G_A,1 = G_A,2 = 0`, `W = 32,768 · 101,726 = 3,333,357,568`,
  - `C_q,j = 2 + 0 = 2`, `C_a,j = 101,725 · 32,768 + 12,800 = 3,333,337,600`, `C = 3,333,337,602`,
  - `G_P,1 = 101,725 · 98,304 = 9,999,974,400`, `G_P,2 = 0`, `P = S_1 + G_P,1 = 19,999,961,600`.
- Client gates (`rules.md` §5.3 using `reference_circuits.py`):
  - `D(10^{10}, 98,304) = 88`, `E(10^{10}, 9,999,974,400) = 37`, `D(10^{10}, 25,600) = 277`,
  - `Sel(X, 101,725) = 101,725 · 163,837 + 3 · 101,724 = 16,666,623,997`,
  - `L = 649 + 0 + 88 + 37 + 277 + 16,666,623,997 + 76,797 + 3 = 16,666,701,848`.
- Error bounds: `ε_c = max(0, 0) = 0`, `ε_p = 2^{-128} + 0 = 2^{-128} ≤ 2^{-128}`.

## 6. Native points & nominations

`costs.py` declares `tri_q0_k128`, `tri_q1_k128`, `tri_q10_k128`, and `split_25600`, and nominates the single
direct sum `101,725 × tri_q0_k128 + 1 × split_25600` at `n = 10^{10}`.

## 7. Relation to published work

- **Source.** Pairwise-XOR storage on `K_3` belongs to the family of small-storage coded/combinatorial 2-server PIR
  and complements our accepted half-storage `split-db` (`6da29c10`) and even/odd `parity-xor` (`9bb91d47`) schemes.
- **What is new here.** Using the unique `g = 3` equality `C(g, 2) = g` (so Server 1's 3 pairwise XORs and Server 2's
  3 raw parts both have exact size `S = 1.000n` while supporting 1-part reads with uniform marginals on `{0, 1, 2}`),
  paired with an exact `(5k + 9)`-gate mod-3 trit-adder tree achieving exact statistical privacy error `2^{-k}`,
  power-of-two block parts giving `G_A,j = 0`, and a `5B − 3`-gate combine-then-select reconstructor. At `n = 10^{10}`,
  this cuts server work within `S ≤ 1.0n` and `S ≤ 1.1n` from `5,000,003,584` (`split-db`) down to `3,333,357,568`
  (`−33.33%`) while also reducing `C` by `33.33%` and `L` by `44.44%`.
