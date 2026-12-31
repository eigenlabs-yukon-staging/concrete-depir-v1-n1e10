# Split-Database Half-Storage Two-Server PIR (`split-db-half-storage`) at n = 10^10

> Written against `rules.md` revision 6.4, sections 2 to 8. Each server stores half of the raw database with zero
> preprocessing (`G_P,j = 0`), zero queries (`C_q,j = 0`, `G_Q = 0`), and zero server answer gates (`G_A,j = 0`),
> achieving `S = P = ⌈n_0 / 2⌉` (matching the §4.3 storage floor `⌈n / 2⌉` when `n_0 = n`) together with
> exact server work `W = w·⌈⌈n_0 / 2⌉ / w⌉`. Every cost below is an exact closed form for the circuits described.

Notation. `w = 32768` (one 4 KiB block). All bit arithmetic is over F₂: `⊕` is XOR, `∧` is AND.

## 0. The theorem

**Theorem.** For every integer `n_0 ≥ 2`, let `S_1 = ⌈n_0 / 2⌉`, `S_2 = ⌊n_0 / 2⌋`, `R_1 = ⌈S_1 / w⌉`, and
`R_2 = ⌈S_2 / w⌉`. There is a two-server PIR scheme for databases of `n_0` bits, with perfect correctness
(`ε_c = 0`) and perfect one-server privacy (`ε_p = 0`), whose circuits have, for server `j ∈ {1, 2}`,

| Quantity | Server 1 (`j = 1`) | Server 2 (`j = 2`) |
|---|---|---|
| `S_j` (bits stored) | `S_1 = ⌈n_0 / 2⌉` | `S_2 = ⌊n_0 / 2⌋` |
| `R_j` (read nodes) | `R_1 = ⌈S_1 / w⌉` | `R_2 = ⌈S_2 / w⌉` |
| `B_j` (distinct blocks read) | `R_1` | `R_2` |
| `U_j` (distinct stored bits used) | `S_1` | `S_2` |
| `G_A,j` (answer gates) | `0` | `0` |
| `G_P,j` (preprocessing gates) | `0` | `0` |
| `C_q,j`, `C_a,j` (message lengths) | `0`, `S_1` | `0`, `S_2` |

and, for the client,

    G_Q = 0,
    G_R = 3·(n_0 − 1).

Hence the scored costs of a native point (`S_1 ≥ S_2` and `R_1 ≥ R_2`) are

    W = w·⌈⌈n_0 / 2⌉ / w⌉,
    S = ⌈n_0 / 2⌉,
    C = ⌈n_0 / 2⌉,
    L = 3·(n_0 − 1),
    P = ⌈n_0 / 2⌉,

with error bounds `ε_c = ε_p = 0` (`perfect`).

**Corollary (Exact candidate at `n = 10^{10}`).** Instantiating the theorem at `n_0 = 10^{10}` (`S_1 = S_2 = 5·10^9`,
`R_1 = R_2 = ⌈5·10^9 / 32768⌉ = 152,588`) satisfies `⌈n/2⌉ ≤ S ≤ 10^{14}`, has perfect correctness and perfect
privacy, and achieves exact scored costs:

    W = 5,000,003,584,
    S = 5,000,000,000,
    C = 5,000,000,000,
    L = 29,999,999,997,
    P = 5,000,000,000.

## 1. The scheme

**Index.** The index `i ∈ [n_0]` arrives as `ℓ = ⌈log₂ n_0⌉` unsigned binary wires `i_0, …, i_{ℓ−1}` (LSB first).

**Stored structure and layout.** Partition the database `x = (x_0, …, x_{n_0 − 1}) ∈ {0, 1}^{n_0}` into two
contiguous halves:
- Server 1 stores `DS_1 = (x_0, …, x_{S_1 − 1}) ∈ {0, 1}^{S_1}`, with bit `x_p` at bit position `p ∈ [0, S_1)`
  (`S_1 = ⌈n_0 / 2⌉`). Block `t ∈ [0, R_1)` holds bit positions `[t·w, min((t + 1)·w, S_1))`; positions `≥ S_1` in
  the final block are not stored (`rules.md` §3).
- Server 2 stores `DS_2 = (x_{S_1}, …, x_{n_0 − 1}) ∈ {0, 1}^{S_2}`, with bit `x_{S_1 + p}` at bit position
  `p ∈ [0, S_2)` (`S_2 = ⌊n_0 / 2⌋`). Block `t ∈ [0, R_2)` holds bit positions `[t·w, min((t + 1)·w, S_2))`.

**Query.** The client uses `0` coins, sends empty queries `q_1 = ε` (`C_{q,1} = 0`) and `q_2 = ε` (`C_{q,2} = 0`),
and retains the index wires `i_0, …, i_{ℓ−1}` as client state (`G_Q = 0`).

**Answer.** Server `j ∈ {1, 2}` issues `R_j = ⌈S_j / w⌉` read nodes at fixed hard-wired constant addresses
`0, 1, …, R_j − 1` (`0` gates, all addresses in `[0, ⌈S_j / w⌉)`), and wires the `S_j` stored output bits of
these reads directly as its answer `a_j = DS_j ∈ {0, 1}^{S_j}` (`G_A,j = 0`, `C_{a,j} = S_j`).

**Reconstruct.** The client concatenates `a_1 ‖ a_2 = (x_0, …, x_{n_0 − 1})` by wiring and selects bit `x_i` using
the binary multiplexer tree `build_reconstruct` (`M(n_0, 1)` from `reference_circuits.py`).

## 2. Correctness

On every database `x ∈ {0, 1}^{n_0}` and every index `i ∈ [n_0]`, `a_1 = (x_0, …, x_{S_1 − 1})` and
`a_2 = (x_{S_1}, …, x_{n_0 − 1})`, so `a_1 ‖ a_2 = x`. By induction on level `L = 0, 1, …, ℓ` of `build_reconstruct`:
at level `L`, `items[k]` (`0 ≤ k < ⌈n_0 / 2^L⌉`) holds `x_{k·2^L + (i mod 2^L)}` whenever
`k·2^L + (i mod 2^L) < n_0`. Base `L = 0` holds trivially (`items[k] = x_k`). Passing from `L` to `L + 1`:
- Each pair `(items[2j], items[2j + 1])` is combined by `MUX(i_L, items[2j], items[2j + 1])`, which outputs
  `items[2j]` when `i_L = 0` (i.e., `i mod 2^{L+1} < 2^L`) and `items[2j + 1]` when `i_L = 1` (i.e.,
  `i mod 2^{L+1} ≥ 2^L`), preserving the invariant for `k' = j`.
- If `len(items)` is odd, the final carried item `items[2j]` satisfies `(2j + 1)·2^L ≥ n_0`, so every valid index
  `i < n_0` in `[2j·2^L, n_0)` has `i_L = 0`, preserving the invariant for `k' = j` without a MUX.

At level `ℓ`, `len(items) = 1` and `items[0] = x_{0 + (i mod 2^ℓ)} = x_i`. Correctness is **perfect** (`ε_c = 0`). ∎

## 3. Privacy

Server `j`'s view is `DS_j` (independent of `i`) and the empty query `q_j = ε` (constant across all `i`). Neither
server uses coins. Hence for each server `j ∈ {1, 2}`, every database `x`, and every two indices `i, i'`, the
statistical distance between the server's views is `0`: privacy is **perfect** (`ε_p = 0`). ∎

## 4. Circuits, exact gate counts, and honest-execution §5 no-padding proof

- **Preprocess (`G_P,j = 0`):** Wiring only. Every stored bit of `DS_1` (`S_1` bits) and `DS_2` (`S_2` bits) is read
  on every execution and feeds `Reconstruct`, so `U_j = S_j` and zero stored bits are padding (§5 kind 1).
- **Query (`G_Q = 0`, `C_q,j = 0`):** Wiring only. Zero message bits are sent to servers.
- **Answer (`G_A,j = 0`, `R_j = B_j = ⌈S_j / w⌉`):** Read nodes address distinct constants `0, …, R_j − 1` (zero
  static duplicate reads, §5 kind 4). Every bit of `a_j` (`S_j` bits) feeds `Reconstruct` and equals a distinct
  independent database bit (zero ignored or duplicate message bits, §5 kind 2).
- **Reconstruct (`G_R = 3·(n_0 − 1)`):** Each two-way multiplexer `MUX(s, a, b) = a ⊕ (s ∧ (a ⊕ b))` uses `3`
  gates (`d = a ⊕ b`, `m = s ∧ d`, `o = a ⊕ m`) and reduces `len(items)` by `1`. Reducing `n_0` items to `1` uses
  exactly `n_0 − 1` multiplexers and hence `3·(n_0 − 1)` gates, with zero merges, zero constant folds, and zero
  standalone NOT gates.

**Honest-execution irredundancy proof for `Reconstruct` (`rules.md` §5 kind 3).** Because `a_1 ‖ a_2 = x`, every
`(x, i) ∈ {0, 1}^{n_0} × [n_0]` is an honest protocol execution. Consider any two-way multiplexer
`MUX(i_L, a, b)` at level `L`, pairing `items[2j]` (whose subtree depends only on `x_A` for
`A = [2j·2^L, (2j + 1)·2^L)` and `i_0, …, i_{L−1}`) and `items[2j + 1]` (whose subtree depends only on `x_B` for
`B = [(2j + 1)·2^L, min(n_0, (2j + 2)·2^L))` and `i_0, …, i_{L−1}`). Because `2j + 1 < len(items) = ⌈n_0 / 2^L⌉`,
we have `(2j + 1)·2^L < n_0`, so both `i_A = 2j·2^L ∈ A` and `i_B = (2j + 1)·2^L ∈ B` are valid indices in `[0, n_0)`.
Both `i_A` and `i_B` have identical low bits `i_0 = … = i_{L−1} = 0` and identical high bits `(i_{L+1}, …, i_{ℓ−1})`
equal to the binary representation of `j`, so every ancestor MUX on the path from this MUX to the root selects this
MUX's output wire for both `i = i_A` and `i = i_B`. Meanwhile `i_A` has `i_L = 0` (`a = x_{i_A}`) and `i_B` has
`i_L = 1` (`b = x_{i_B}`). Fix all database bits `x_k = 0` for `k ∉ {i_A, i_B}` and vary the independent bits
`(x_{i_A}, x_{i_B}) ∈ {0, 1}^2` under `i ∈ {i_A, i_B}`.

Every non-descendant wire `h` of a gate `g ∈ {d, m, o}` in this MUX belongs to one of four disjoint classes:
(i) a constant or index wire or wire outside this MUX's subtree (depends on neither `x_{i_A}` nor `x_{i_B}`),
(ii) a wire strictly inside `a`'s subtree (independent of `x_{i_B}`),
(iii) a wire strictly inside `b`'s subtree (independent of `x_{i_A}`), or
(iv) an earlier gate of the same MUX (`d` when `g ∈ {m, o}`; `m` when `g = o`).
Now check each gate against all non-descendant wires `h` and constants `{0, 1}`:
1. *Gate `d = a ⊕ b`:* at `i = i_B` (`i_L = 1`), `out = x_{i_A} ⊕ d`, so preserving `out = x_{i_B}` forces
   `d = x_{i_A} ⊕ x_{i_B}` for all `(x_{i_A}, x_{i_B}) ∈ {0, 1}^2`. This function depends non-trivially on both
   `x_{i_A}` and `x_{i_B}`, ruling out every wire in classes (i), (ii), and (iii) (and class (iv) is empty for `d`).
2. *Gate `m = i_L ∧ d`:* at `i = i_B`, `out = x_{i_A} ⊕ m`, forcing `m = x_{i_A} ⊕ x_{i_B}` (ruling out classes
   (i), (ii), (iii)). At `i = i_A` (`i_L = 0`), `out = x_{i_A} ⊕ m`, forcing `m = 0`, whereas `d = x_{i_A} ⊕ x_{i_B}`
   is `1` at `(x_{i_A}, x_{i_B}) = (0, 1)` (ruling out `h = d`).
3. *Gate `o = a ⊕ m`:* `out = o` at both `i_A` and `i_B`, forcing `o = x_{i_A}` at `i = i_A` (depends on `x_{i_A}`,
   ruling out classes (i), (iii), and `h = m`, since `m = 0` at `i_A`) and `o = x_{i_B}` at `i = i_B` (depends on
   `x_{i_B}`, ruling out class (ii)), while at `i = i_A`, `(x_{i_A}, x_{i_B}) = (0, 1)` gives `o = 0 ≠ 1 = d`
   (ruling out `h = d`).

Thus no gate in `Reconstruct` can be replaced by a constant or by any non-descendant wire in the circuit without
breaking correctness on an honest execution `(x, i)`.

*Smallest-parameter hand check (`n_0 = 2`):* `S_1 = S_2 = 1`, `R_1 = R_2 = 1`, `G_A,j = G_P,j = G_Q = 0`,
`G_R = 3·(2 − 1) = 3` (one `MUX(i_0, x_0, x_1)`). For `n_0 = 3`: `S_1 = 2, S_2 = 1`, `G_R = 6` (two MUXes).
`costs.small_case_test()` exhaustively verifies exact gate count `3·(n_0 − 1)` and full correctness across all
`(x, i)` for `n_0 = 2, …, 10` (plus 256 deterministic databases for `n_0 ∈ {11, 12}`, `24,320` total checks), and
`odc_scan.py` confirms `0` removable gates on `M(n_0, 1)` for every `n_0 ∈ [2, 12]`.

## 5. Exact evaluation at `n = 10^{10}`

Setting `n_0 = 10^{10}` (`pad` with `n_0 = n`):
- `S_1 = S_2 = 5,000,000,000` (hits the exact §4.3 storage floor `⌈n/2⌉`).
- `R_1 = R_2 = ⌈5,000,000,000 / 32,768⌉ = 152,588` (`152,587 · 32,768 = 4,999,970,816 < 5·10^9 < 5,000,003,584`).
- `W = 32,768 · 152,588 + 0 = 5,000,003,584`.
- `S = C = P = 5,000,000,000`.
- `L = 0 + 3·(10^{10} − 1) = 29,999,999,997`.

## 6. Native points

`costs.py` declares the single native point `split_10000000000` (`n_0 = 10^{10}`), with no direct-sum nominations.

## 7. Relation to published work

This is the classical two-server split-database download baseline achieving the information-theoretic storage floor
`S_1 + S_2 = n` (the two-server counterpart of the full-download example in `rules.md` §4.2), with explicit
Boolean-circuit accounting and an honest-execution irredundancy proof for `M(n_0, 1)` under `rules.md` revision 6.4.
