# Half-Space Complement-Folded Finite-Difference Two-Server PIR (`fd-halfspace-4KiB`) at n = 10^10

> Written against `rules.md` revision 6.4, sections 2 to 8. For any odd degree `D ≥ 5` and `m = 2D − 1`, the
> homogeneous degree-`D` multilinear polynomial vanishes identically on the entire lower half-space `{y : |y| < D}`
> (`2^{m−1}` points), while the simple involution `φ(y) = y_{0..m−2} ⊕ (¬y_{m−1})·1^{m−1}` bijects the upper
> half-space `{y : |y| ≥ D}` onto `{0, 1}^{m−1}`. Storing only `{y : |y| ≥ D}` halves per-server storage from
> `w·2^m` to `w·2^{m−1}` with only `G_A,j = 2(m − 1)` server gates total (`0` address-ranking adders, `0` unused
> stored blocks, and statically distinct read addresses). At `n = 10^{10}`, the single padded point `m21D11`
> (`D = 11, m = 21`) achieves `W = 914,096,168` at `S = 34,359,738,368` (`3.436n ≤ 4n`). Every cost below is exact.

Notation. `w = 32768` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` outside `0 ≤ b ≤ a`).
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m − 1}`. All bit arithmetic is over F₂: `⊕` is XOR, `∧` is AND,
`∨` is OR.

## 0. The theorem

**Theorem.** Let `D ≥ 5` be an odd integer, and put `m = 2D − 1` and `r = (D − 1) / 2`. Define

    Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t)),
    Pyr(D)  = 14·r^2 + 4·r + 2 · Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1) · (2·min(r − s, m − 1 − p) + 1).

There is a two-server PIR scheme for databases of `n_0 = w·C(m, D)` bits, with perfect correctness (`ε_c = 0`) and
perfect one-server privacy (`ε_p = 0`), whose circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `w·2^{m−1}` |
| `R_j` (read nodes) | `V(m, r)` |
| `B_j` (distinct blocks read) | `V(m, r)` |
| `U_j` (distinct stored bits used) | `w·V(m, r)` |
| `G_A,j` (answer gates) | `2·(m − 1)` |
| `G_P,j` (preprocessing gates) | `w·Z(m, D)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `w·V(m, r)` |

and, for the client,

    G_Q = Q(D),
    G_R = Σ_{s=2..r} C(m, s) + 2·Pyr(D) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1),

where `Q(D)` is the exact gate count of the query circuit `build_query(D)` of §4.3 (computed deterministically by
`costs.py`). Hence the scored costs of a native point are

    W = w·V(m, r) + 2·(m − 1),
    S = w·2^{m−1},
    C = m + w·V(m, r),
    L = Q(D) + G_R,
    P = w·2^{m−1} + w·Z(m, D),

with error bounds `ε_c = ε_p = 0` (`perfect`).

**Corollary (Headline padded candidate `m21D11` at `n = 10^10`, `S ≤ 4n`).** Setting `D = 11` (`m = 21`, `r = 5`,
`n_0 = 32,768 · C(21, 11) = 11,557,797,888 ≥ 10^{10}`, `V(21, 5) = 27,896`, `Z(21, 11) = 7,654,460`,
`Pyr(11) = 86,328`, `Q(11) = 2,161`) and padding to `n = 10^{10}` per `rules.md` §5.1 satisfies
`5·10^9 ≤ S ≤ 4·10^{10} ≤ 10^{14}`, has perfect correctness and perfect privacy, and achieves exact scored costs:

    W = 914,096,168,
    S = 34,359,738,368,
    C = 914,096,149,
    L = 3,656,708,526,
    P = 285,181,083,648.

## 1. The scheme

**Index.** The index `i ∈ [n_0]` arrives as `⌈log₂(w·C(m, D))⌉` binary wires. Its low 15 bits are the copy number
`c = i mod w` and the remaining bits are the rank `s = ⌊i / w⌋ ∈ [C(m, D)] = [C(m, D − 1)]` (pure wiring since
`w = 2^{15}`). The rank `s` names the `s`-th `(D − 1)`-subset `S' ⊆ [m]` in colex order, and the target `D`-subset
is its complement `S = [m] \ S'` (`|S| = m − (D − 1) = D`).

**Polynomials.** Copy `u ∈ [w]` has one coefficient `a^u_T = x_{w·rank([m] \ T) + u}` for each `D`-subset `T ⊆ [m]`,
defining the homogeneous degree-`D` multilinear polynomial over F₂:

    f_u(y) = ⊕_{|T| = D} a^u_T · ∏_{p ∈ T} y_p,    y ∈ {0, 1}^m.

Crucially, `f_u(y) = 0` identically whenever `|y| < D`.

**Half-space complement-folding bijection.** Define `φ : {0, 1}^m → {0, 1}^{m − 1}` by

    φ(y)_p = y_p ⊕ (1 ⊕ y_{m−1}) = (y_p if y_{m−1} = 1 else ¬y_p),    p ∈ [m − 1].

For any `a ∈ {0, 1}^{m − 1}`, its two preimages under `φ` are `y^{(1)} = (a, 1)` (weight `|a| + 1`) and
`y^{(0)} = (¬a, 0)` (weight `m − 1 − |a|`). Their weights sum to `m = 2D − 1`, so **exactly one** of
`{y^{(0)}, y^{(1)}}` has weight `≥ D` and the other has weight `≤ D − 1`. Hence `φ` restricts to a **bijection**
from `{y ∈ {0, 1}^m : |y| ≥ D}` onto `{0, 1}^{m − 1}` (`2^{m − 1}` points).

**Stored structure and layout (both servers identical).** For every `y ∈ {0, 1}^m` with `|y| ≥ D`, block number
`int(φ(y)) ∈ [0, 2^{m − 1})` occupies bit positions `[int(φ(y))·w, (int(φ(y)) + 1)·w)` of `DS_j`, and bit
`u ∈ [w]` of that block stores `f_u(y)`. Thus `S_j = w·2^{m − 1}`, every block in `[0, 2^{m − 1})` is occupied by
a unique `|y| ≥ D` evaluation vector, and zero all-zero `|y| < D` blocks are stored.

**Query.** From rank `s`, the client computes `v' = 1_{S'} ∈ {0, 1}^m` (`|S'| = D − 1`) via `build_unrank(m, D − 1)`,
draws `m` independent uniform coins `z ∈ {0, 1}^m`, and sends `q_1 = z` to Server 1 and
`q_2 = z ⊕ 1_S = z ⊕ (¬v') = (z XNOR v')` to Server 2, retaining `(v', q_1, q_2, c)` as client state.

**Answer.** Server `j ∈ {1, 2}` receives `q_j ∈ {0, 1}^m`, computes `base_0[p] = q_{j, p} XNOR q_{j, m−1}` and
`base_1[p] = q_{j, p} XOR q_{j, m−1}` for `p ∈ [m − 1]` (`2(m − 1)` gates total), and for every `E ⊆ [m]` with
`|E| ≤ r` (in fixed public order: by increasing `|E|`, then lexicographically) reads block `int(φ(q_j ⊕ 1_E))` and
outputs it as `A_{j, E} ∈ {0, 1}^w`.

**Reconstruct.** From `(v', q_1, q_2, c)` and answers `(A_{1, E}, A_{2, E})_{|E| ≤ r}`, the client forms:
- subset predicates `π_E = [E ⊆ S] = ⋀_{p ∈ E} (¬v'_p)` (`|E| ≤ r`),
- weight-threshold flags `g_{j, E} = [|q_j ⊕ 1_E| ≥ D]` for `j ∈ {1, 2}`, `|E| ≤ r`,
- combined masks `h_{j, E} = π_E ∧ g_{j, E}` (`h_{j, ∅} = g_{j, ∅}`),
- per-copy sums `acc_u = ⊕_{|E| ≤ r} ((h_{1, E} ∧ A_{1, E, u}) ⊕ (h_{2, E} ∧ A_{2, E, u}))` for `u ∈ [w]`,
and selects `out = acc_c` via `M(w, 1)`.

## 2. Correctness

Fix any database `x`, any index `i = w·s + c` (`S = [m] \ S'`, `|S| = D`), and any coins `z ∈ {0, 1}^m`. For every
`j ∈ {1, 2}` and every `E ⊆ [m]` with `|E| ≤ r`:
- If `|q_j ⊕ 1_E| ≥ D`, then `g_{j, E} = 1` and `A_{j, E, u} = DS_j[φ(q_j ⊕ 1_E)][u] = f_u(q_j ⊕ 1_E)`.
- If `|q_j ⊕ 1_E| < D`, then `g_{j, E} = 0`, so `g_{j, E} ∧ A_{j, E, u} = 0 = f_u(q_j ⊕ 1_E)`.

Therefore `g_{j, E} ∧ A_{j, E, u} = f_u(q_j ⊕ 1_E)` holds **identically** for every `j, E, u`. Since `D = 2r + 1`
is odd, the subsets `E ⊆ S` with `|E| ≤ r` and their complements `S \ E` (with `|S \ E| ≥ r + 1`) partition `2^S`,
and `q_2 ⊕ 1_E = z ⊕ 1_{S \ E}`. Hence

    acc_c = ⊕_{E ⊆ S, |E| ≤ r} (f_c(z ⊕ 1_E) ⊕ f_c(z ⊕ 1_{S \ E})) = ⊕_{F ⊆ S} f_c(z ⊕ 1_F) = Δ_S f_c(z) = a^c_S = x_i,

because every monomial `∏_{p ∈ T} y_p` (`|T| = D`) vanishes under `Δ_S` unless `T = S`, where `Δ_S(∏_{p ∈ S} y_p) = 1`.
Correctness is **perfect** (`ε_c = 0`). ∎

## 3. Privacy

Server `j`'s stored data `DS_j` does not depend on `i`, and `Answer_j` uses no server coins. For every fixed `i`
(hence fixed `S`), `q_1 = z` is uniform on `{0, 1}^m` and `q_2 = z ⊕ 1_S` is a bijection on `{0, 1}^m` and hence
uniform on `{0, 1}^m`. Privacy is **perfect** (`ε_p = 0`). ∎

## 4. Circuits, exact gate counts, and §5 no-padding proof

### 4.1 Preprocessing: `G_P,j = w·Z(m, D)`, `S_j = w·2^{m−1}`

For each copy `u ∈ [w]`, the standard subset zeta transform (Yates DP over coordinates `p = 0, …, m − 1`) starts
with `f_u(1_T) = a^u_T` for `|T| = D` and `0` elsewhere, and at step `p` updates `f[y] ← f[y] ⊕ f[y ⊕ e_p]` only
when both `y` and `y ⊕ e_p` are reachable from some `|T| = D` via steps `0..p − 1`. Because adding coordinate
bits only increases Hamming weight, every non-zero intermediate and final entry has `|y| ≥ D`; zero gates ever
touch `{y : |y| < D}`, and the final non-zero entries are precisely `{f_u(y) : |y| ≥ D}` (placed directly at block
`φ(y)` by wiring). At step `p`, the number of non-zero XOR gates is
`Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1)·(2^p − V(p, D − t))`, summing to `Z(m, D)` per copy and `w·Z(m, D)`
total. Every stored block in `[0, 2^{m − 1})` is read with positive probability `V(m, r) / 2^{m−1}`, so zero stored
bits are padding (§5 kind 1).

### 4.2 Answer: `G_A,j = 2·(m − 1)`, `R_j = B_j = V(m, r)`

For any `E ⊆ [m]` (`|E| ≤ r`), let `y = q_j ⊕ 1_E`:
- If `m − 1 ∉ E`: `y_{m−1} = q_{j, m−1}`, so for each `p ∈ [m − 1]`,
  `φ(y)_p = (q_{j, p} ⊕ [p ∈ E]) ⊕ (1 ⊕ q_{j, m−1}) = base_1[p]` if `p ∈ E` else `base_0[p]`.
- If `m − 1 ∈ E`: `y_{m−1} = 1 ⊕ q_{j, m−1}`, so for each `p ∈ [m − 1]`,
  `φ(y)_p = (q_{j, p} ⊕ [p ∈ E]) ⊕ q_{j, m−1} = base_0[p]` if `p ∈ E` else `base_1[p]`.

Thus computing `base_0[p] = q_{j, p} XNOR q_{j, m−1}` (`m − 1` XNOR gates) and `base_1[p] = q_{j, p} XOR q_{j, m−1}`
(`m − 1` XOR gates) — exact `2(m − 1)` gates, zero standalone NOTs — supplies every bit of all `V(m, r)` read
addresses by pure wiring. Every `base_0[p]` (`base_1[p]`) is directly an output address wire for `E = ∅`
(`E = {p}`) depending on the unique input pair `(q_{j, p}, q_{j, m−1})`, so zero gates are replaceable (§5 kind 3).

**Zero static duplicate reads (§5 kind 4):** Suppose `φ(q_j ⊕ 1_E) = φ(q_j ⊕ 1_{E'})` for two subsets `E, E'` with
`|E|, |E'| ≤ r`. Since `φ(y) = φ(y') ⇔ y' ∈ {y, ¬y}`, either `1_E = 1_{E'}` (so `E = E'`), or
`1_E ⊕ 1_{E'} = 1^m`, which requires `|E| + |E'| ≥ m = 2D − 1 = 4r + 1`, contradicting `|E| + |E'| ≤ 2r`. Thus all
`V(m, r)` read addresses are statically distinct on every `q_j` (`B_j = R_j = V(m, r)`).

### 4.3 Query: `G_Q = Q(D)`

`build_query(D)` calls the exact uniform ODC-clean colex unranking circuit `build_unrank(m, D − 1)` (with
`D − 1 = (m − 1)/2 < m/2`, inside the verified range) to compute `v' = 1_{S'}` (`|S'| = D − 1`), then computes
`q_2 = z XNOR v' = z ⊕ 1_S` in `m` gates (absorbing any trailing NOT on `v'[p]` into `XOR`, emitting zero extra
gates). `costs.small_case_test()` exhaustively verifies `build_unrank` on all 10 `UNRANK_SMALL_CASES` covering
100% of rule-level branches (`branch_coverage_report`, `missing == []`) used across `PARAMS = [5, 7, 9, 11]`, and
exhaustively verifies `build_query(5)` on all `126 × 512 = 64,512` valid `(s, z)` pairs.

### 4.4 Reconstruct: `G_R = Σ_{s=2..r} C(m, s) + 2·Pyr(D) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1)`

`build_reconstruct` consists of five stages (all zero standalone NOTs):
1. **Predicates `π_E = ⋀_{p ∈ E} (¬v'_p)` (`2 ≤ |E| ≤ r`):** built inductively by `_and_lit` (absorbing `¬v'_p` into
   4-bit gate tables; `|E| = 1` stays as signed literal `(v'_p, 1)`), using exact `Σ_{s=2..r} C(m, s)` gates.
2. **Two threshold pyramids `build_threshold_pyramid(q_j, D)` (`2 · Pyr(D)` gates):**
   - *Pruned 1-bit DP (`14r^2 + 4r` gates):* computes `dp[i][k] = [|q_j[0..i−1]| ≥ k]` for `i = 1..m` and
     `k ∈ [max(1, r + 1 − (m − i)), min(i, 3r + 1)]` via `dp[i][k] = dp[i − 1][k] ∨ (q_{j, i−1} ∧ dp[i − 1][k − 1])`.
     For `i = 1` (`k = 1`), `dp[1][1] = q_{j, 0}` (`0` gates). For `i ∈ [2, 3r + 1]`, the two boundary cells `k = 1`
     and `k = i` use `1` gate each and the `i − 2` interior cells use `2` gates each (`2i − 2` gates, summing to
     `3r(3r + 1) = 9r^2 + 3r`). For `i = 3r + 1 + j` (`j ∈ [1, r]`), all `3r + 1 − j` cells are interior (`2` gates
     each, summing to `5r^2 + r`). Total DP gates: `14r^2 + 4r`.
   - *Monotone 2-gate pyramid:* for `s = 1..r` and each `s`-subset `E = E' ∪ {p}` (`p = max(E)`), because `E` can
     be extended by at most `rad = min(r − s, m − 1 − p)` larger elements, compute `F(E, t) = [|q_j ⊕ 1_E| ≥ t]` for
     `t ∈ [D − rad, D + rad]` via `F(E, t) = F(E', t + 1) ∨ (¬q_{j, p} ∧ F(E', t − 1))` (`2` gates, exact since
     `F(E', t − 1) ≥ F(E', t + 1)` and flipping `q_{j, p}` shifts weight by `+1` if `q_{j, p} = 0` and `−1` if `1`).
     With zero merges and zero unreachable gates, this uses
     `2 · Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1)·(2·min(r − s, m − 1 − p) + 1)` gates, totaling `Pyr(D)` per server.
3. **Combined masks `h_{j, E} = π_E ∧ g_{j, E}` (`1 ≤ |E| ≤ r`):** `2·(V(m, r) − 1)` gates (absorbing `¬v'_p` for
   `|E| = 1`; `h_{j, ∅} = g_{j, ∅}` takes `0` gates).
4. **Per-copy masked accumulation (`w·(4·V(m, r) − 1)` gates):** for each `u ∈ [w]` and `E`, compute
   `M_{E, u} = (h_{1, E} ∧ A_{1, E, u}) ⊕ (h_{2, E} ∧ A_{2, E, u})` (`3` gates) and XOR across all `V(m, r)`
   subsets (`V(m, r) − 1` gates), totaling `w·(4·V(m, r) − 1)` gates.
5. **Copy selector `M(w, 1)` (`3·(w − 1)` gates):** selects `acc_c` from `(acc_0, …, acc_{w−1})`.

**Honest-execution irredundancy for `Reconstruct` (`rules.md` §5 kind 3).**
- *Threshold pyramids (`2·Pyr(D)` gates):* Both `q_1 = z` and `q_2 = z ⊕ 1_S` are marginally uniform over all
  `2^m` strings `{0, 1}^m` independently of `S`, and each `g_{j, E}` is observable at `out` when `E ⊆ S` and
  `x = x^{(T, c)}` (`T ⊆ q_j ⊕ 1_E`). Every DP cell and pyramid gate computes a distinct threshold function on
  `{0, 1}^m` (`costs.verify_pyramid_kind3_D5()` exhaustively verifies `0` global non-descendant wire replacements
  on `D = 5, m = 9` over all `512` inputs).
- *Predicates `π_E` and masks `h_{j, E}`:* Since `z` is independent of `S`, for every `1 ≤ |E| ≤ r` all four pairs
  `(π_E, g_{j, E}) ∈ {0, 1}^2` occur on honest executions, and for `π_E = π_{E'} ∧ ¬v'_p` (`|E| ≥ 2`), all four
  pairs `(π_{E'}, ¬v'_p) ∈ {0, 1}^2` occur on valid `D`-subsets `S` while `z = 1_S ⊕ 1_E, x = x^{(S, 0)}` forces
  `g_{1, E} = 1, A_{1, E, 0} = 1, g_{2, E} = 0`, exposing `π_E` directly at `out`.
- *Per-copy masking `h_{j, E} ∧ A_{j, E, u}`, server XOR `M_{E, u}`, and accumulator `acc_u^{(t)}`:* Because
  `|[m] \ S| = D − 1 < D`, every `y` with `|y| ≥ D` intersects `S` in at least one coordinate `p* ∈ S`, where
  `y_1 = q_1 ⊕ 1_E` and `y_2 = q_2 ⊕ 1_E` disagree; hence single-monomial databases `x^{(T, u)}` (`T ⊆ y_1, p* ∈ T`)
  independently set `(A_{1, E, u}, A_{2, E, u})` to all four pairs in `{0, 1}^2` when `h_{1, E} = h_{2, E} = 1`,
  and `(h_{j, E}, A_{j, E, u})` takes all four pairs in `{0, 1}^2` (with `h_{j, E} = 0, A_{j, E, u} = 1` realized by
  `|y_j| < D` and `x = x^{(T, u)}` for `T ⊆ ¬y_j`). For `acc_u^{(t)} = acc_u^{(t−1)} ⊕ M_{E_t, u}` (`t ≥ 1`),
  honest executions realize all four pairs `(0, 0)` (`x = 0`), `(0, 1)` (`E_t ⊆ S`, `z = 1_S ⊕ 1_{E_t}`,
  `x = x^{(S, u)}`), `(1, 0)` (`E_t ⊈ S`, `z = 1_S`, `x = x^{(S, u)}`), and `(1, 1)` (`E_t ⊆ S`, `K ⊆ [m] \ S`
  with `|K| = |E_t|`, `z = 1_S ∨ 1_K`, `x = x^{((S \ E_t) ∪ K, u)}`, giving `g_{2, E} = 0` for all `E` and
  `M_{E, u} = [E ⊆ E_t]`, so `acc_u^{(t−1)} = (2^{|E_t|} − 1) mod 2 = 1` and `M_{E_t, u} = 1`).
- *Multiplexer tree `M(w, 1)`:* Setting `z = 1_S` makes `acc_u = a^u_S` independently across all `u ∈ [w]`.

## 5. Exact evaluation of headline point `m21D11` at `n = 10^10` (`pad`, `rules.md` §5.1)

Set `D = 11` (`m = 21, r = 5`):
- `C(21, 11) = 352,716`, `n_0 = 32,768 · 352,716 = 11,557,797,888 ≥ 10^{10}` (`pad` applies directly).
- `S = 32,768 · 2^{20} = 34,359,738,368` (`3.4360n`, satisfying `5·10^9 ≤ S ≤ 4·10^{10} ≤ 10^{14}`).
- `V(21, 5) = 1 + 21 + 210 + 1,330 + 5,985 + 20,349 = 27,896`.
- `R = B = 27,896`, `U = C_a = 32,768 · 27,896 = 914,096,128`, `G_A = 2 · 20 = 40`, `C_q = 21`.
- `W = 32,768 · 27,896 + 40 = 914,096,168`.
- `C = 21 + 914,096,128 = 914,096,149`.
- `Z(21, 11) = 7,654,460`, `G_P = 32,768 · 7,654,460 = 250,821,345,280`, `P = S + G_P = 285,181,083,648`.
- `G_Q = Q(11) = 2,161`.
- `Pyr(11) = (14·25 + 4·5) + 85,958 = 370 + 85,958 = 86,328`.
- `G_R = 27,874 + 2·86,328 + 2·27,895 + 32,768·(4·27,896 − 1) + 3·32,767 = 3,656,706,365`.
- `L = 2,161 + 3,656,706,365 = 3,656,708,526`.

## 6. Native points

`costs.py` declares `m9D5`, `m13D7`, `m17D9`, and headline `m21D11` (`D ∈ {5, 7, 9, 11}`), with no direct sums
nominated.

## 7. Relation to published work

- **Source.** Builds on Henzinger and Ragavan's odd-degree finite-difference PIR over F₂ (EUROCRYPT 2026; ePrint
  2025/2008) and the uniform ODC-clean `build_unrank` circuit from the challenge starter and `a5ee8bdc`.
- **What is new here.** Setting `m = 2D − 1` (just above the `D ≤ m/2` boundary) makes the non-zero evaluation
  domain `{y : |y| ≥ D}` have exact cardinality `2^{m−1}` and biject onto `{0, 1}^{m−1}` via the `2(m − 1)`-gate
  complement-folding map `φ(y) = y_{0..m−2} ⊕ (¬y_{m−1})·1^{m−1}` with statically distinct read addresses, paired
  with a closed-form pruned monotone threshold pyramid (`Pyr(D)` gates) on the client. At `n = 10^{10}`, this cuts
  server work within `S ≤ 4n` to `W = 914,096,168` (`S = 3.436n`) — `5.47×` lower than `split-db` and `2.15×` lower
  than full-table FD.
