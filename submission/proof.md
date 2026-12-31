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

**Answer.** Server `j ∈ {1, 2}` receives `q_j ∈ {0, 1}^m`, computes `base_0[p] = q_{j, p} XNOR q_{j, m−1}`
(`m − 1` two-input XNOR gates) and `base_1[p] = NOT(base_0[p])` (`m − 1` standalone NOT gates feeding only read
addresses, `2(m − 1)` gates total), and for every `E ⊆ [m]` with `|E| ≤ r` (in fixed public order: by increasing
`|E|`, then lexicographically) reads block `int(φ(q_j ⊕ 1_E))` and outputs it as `A_{j, E} ∈ {0, 1}^w`.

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

Thus computing:
1. `base_0[p] = q_{j, p} XNOR q_{j, m−1}` (`m − 1` two-input XNOR gates, `p ∈ [m − 1]`), and
2. `base_1[p] = NOT(base_0[p])` (`m − 1` standalone NOT gates, `p ∈ [m − 1]`),

gives exact `G_A,j = 2·(m − 1)` gates, supplying every bit of all `V(m, r)` read addresses by pure wiring.

**Exact §5 kind-3 irredundancy of `Answer_j`:**
- Each `base_0[p]` (`p ∈ [m − 1]`) is a two-input gate computing the unique function `q_{j, p} XNOR q_{j, m−1}`
  directly emitted as address bit `p` of read `E = ∅`. Its only descendant is `base_1[p] = NOT(base_0[p])`;
  every non-descendant wire depends on a different subset of primary inputs `{q_{j, 0}, …, q_{j, m−1}}`, so no
  constant or non-descendant wire (or its negation) equals `base_0[p]`.
- Each `base_1[p] = NOT(base_0[p])` (`p ∈ [m − 1]`) is directly emitted as address bit `p` of read `E = {p}`
  and feeds **only read addresses** (zero consuming two-input gates, mechanically asserted for all listed `D` in
  `costs.small_case_test()`). Because negation on read addresses is not free (`rules.md` §3), `base_1[p]` cannot
  be absorbed into any consuming two-input gate and falls squarely under the explicit §5 kind-3 exemption:
  *"except a NOT gate whose output directly feeds a read address or a circuit output, where negation cannot be
  absorbed into a consuming two-input gate"*.

**Zero static duplicate reads (§5 kind 4):** Suppose `φ(q_j ⊕ 1_E) = φ(q_j ⊕ 1_{E'})` for two subsets `E, E'` with
`|E|, |E'| ≤ r`. Since `φ(y) = φ(y') ⇔ y' ∈ {y, ¬y}`, either `1_E = 1_{E'}` (so `E = E'`), or
`1_E ⊕ 1_{E'} = 1^m`, which requires `|E| + |E'| ≥ m = 2D − 1 = 4r + 1`, contradicting `|E| + |E'| ≤ 2r`. Thus all
`V(m, r)` read addresses are statically distinct on every `q_j` (`B_j = R_j = V(m, r)`).

### 4.3 Query: `G_Q = Q(D)`

`build_query(D)` takes rank `s` (`⌈log₂ C(m, D − 1)⌉` wires, LSB first) and mask `z` (`m` wires), computes
`v' = 1_{S'} ∈ {0, 1}^m` (`|S'| = k = D − 1`, `S = [m] \ S'`) via the uniform structural colex unranking circuit
`build_unrank(m, k)` (identical to the accepted `a5ee8bdc` construction, self-contained and proved below for every
odd `D ≥ 5`), and forms `q_2 = z XNOR v' = z ⊕ 1_S` in `m` gates (absorbing any trailing NOT on `v'[p]` into
`XOR`).

**Uniform structural unranking `build_unrank(m, k)` (`k = D − 1`, `m = 2D − 1`, odd `D ≥ 5`).**
The circuit maintains physical state flags `τ_t` for active non-zero remaining counts `t ∈ T ⊆ {1, …, k}` (initially
`τ_k = 1`; the done state `t = 0` emits no gate) and a residual bus `s` (initially `s_0`, width `⌈log₂ C(m, k)⌉`),
using signed literals `(wire, polarity)` so all internal negations are absorbed into two-input gate tables. At
compile time, for every reachable true remaining count `t* ∈ {0, 1, …, k}` it tracks:
- `I_{t*}` (`bus_iv[t*]`): a sorted union of closed integer intervals (merged by `merge_iv_c`, soundly collapsing
  to its enclosing hull `[(a_min, b_max)]` if `len(res) > IV_CAP = 8`; block-splitting `split_blocks_c` over
  `width`-bit blocks soundly collapses to the enclosing block hull whenever `ke − k > BLOCK_CAP = 4`),
- `P_{t*}` (`pending_shifts[t*]`): the set of bit indices `j` where a Rule-4b shift `+2^j` may currently be active,
- `r4b_msb_only[t*]`: when set to `(w_{t*} − 1, C(p, t*))`, records that `t*` was entered exclusively via a
  Rule-4b transition on MSB `j = w_{t*} − 1` from an unshifted predecessor with `s_min − C(p + 1, t* + 1) = C(p, t*)`.

At each step `p = m − 1` down to `0`, the builder executes five uniform rules:
1. **Bus trim:** truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if max is `1`) and reduce
   every `I_{t*}` modulo `2^{b_p}` via `mod_iv_c`.
2. **Per-state comparison & Rule 3 (cap-prefix carry folding):** for each `t ∈ T` (`t ≥ 1`), if `C(p, t) = 0`,
   set `ι_t = τ_t`; if `C(p, t) ≥ C(p + 1, t)`, skip `t` (`p` is never taken). Otherwise, put
   `w_t = min(b_p, ⌈log₂ C(p + 1, t)⌉)`, `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`),
   `c = C(p, t)`, and `neg = 2^{w_t + 1} − c` (bits `k_j`), and form the ripple carry chain of `s[:w_t] + neg`:
   - *`only_msb_ge` shortcut:* if `r4b_msb_only[t] = (w_t − 1, c)`, omit all carry gates at `j ≥ r_t` and set
     top carry `c_{w_t} = s_{w_t − 1}`.
   - *Rule 3 (cap-prefix carry omission):* otherwise, whenever `P_t = ∅`, `j ≥ r_t`, `k_j = 1`, bit `j` of `c` is
     `0`, and `(c & ¬(2^{j+1} − 1)) | 2^j ≥ C(p + 1, t)`, omit the OR gate (`c_{j+1} = c_j`) and mark bit `j` in
     `M_skip`.
3. **Rule 5 (sound guard omission):** omit the state guard `τ_t` (`ι_t = c_{w_t}`) iff for every other reachable
   true state `t' ∈ dom(I) \ {t}` (including `t' = 0` when present), either:
   - *(a) interval exclusion:* under `only_msb_ge`, `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}`; otherwise
     `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < c` (computed exactly by `_max_masked_on_interval`), OR
   - *(b) `t = 1` dominance:* `t = 1`, `t' ≥ 1`, and either `C(p, t') = 0` or (`C(p, t') ≤ c` and `w_{t'} ≥ w_1`).
   Set `v'_p = ∨_{t ∈ T} ι_t` and `τ'_t = (τ_t ∧ ¬ι_t) ∨ ι_{t+1}` for each active `t ≥ 1`. (Note: for all odd
   `D ≥ 5`, `m = 2D − 1 ≥ 9` and `k = D − 1 ≥ 4`, the `k` largest elements `{D, …, 2D − 2}` all exceed `4`, so the
   rank `C(m, k) − 1` reaches true state `t* = 0` before `p = 4`; hence `0 ∈ dom(I)` at every `p ≤ 4`, so the
   small-`m` `p ≤ 4` stay-folding branch never fires anywhere in the theorem's range `D ≥ 5`.)
4. **Rules 1, 2, and 4b (carry-delta residual update):** skip `t = 1` (Rule 1: transitions to `t* = 0`, which never
   reads `s`). For `t ≥ 2`, trim `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉` and update only bits
   `j < min(b_{p−1}, w_t, r_t)` (Rule 2): normally `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))`. Under Rule 4b (eligible iff
   every `j_1 ∈ P_t` satisfies `(j_1 ≥ r_t ∧ j < j_1)` or `(j_1 = j ∧ k_j = 1)`), if `c_j ≠ 0` and
   `_check_multistep_r4b(p, t, j, c, C(p + 1, t))` holds — i.e., `low = c mod 2^j > 0`,
   `s_min = (c & ¬(2^j − 1)) + 2^j` satisfies `s_min + 2^j ≥ C(p + 1, t)`, `hi = min(C(p + 1, t) − 1, s_min + low − 1) − c < 2^j`,
   and the forced-take chain `(p − u, t − u)` satisfies `C(p − u, t − u) ≤ lo_u ≤ hi_u < 2^j` until `t − u = 1` or
   `⌈log₂ C(p − u, t − u − 1)⌉ ≤ j` — replace `c_j` by `1` in the residual update (`s_j ← s_j ⊕ ι_t` if `k_j = 0`,
   no-op if `k_j = 1`) and record `j` in `P'_{t−1}` (and `(j, s_min − c)` in `r4b_msb_only[t − 1]` when
   `j = r_t − 1`, `P_t = ∅`, and `t − 1` has no stay transition).
5. **Masking (`q_2 = z XNOR v'`):** `m` gates (`XOR(z_p, u)` if `v'_p = NOT(u)`, else `XNOR(z_p, v'_p)`).

**Whole-range proof of simulation invariants (I1)–(I3) for every odd `D ≥ 5` (`m = 2D − 1`, `k = D − 1`).**
For any valid rank `s_0 ∈ [0, C(m, k))`, let `S'` be the `s_0`-th `k`-subset in colex order, and at the start of
step `p` let `t* = |S' ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))` be the exact combinatorial
residual. We prove by downward induction on `p = m − 1, …, 0` that:
- **(I1)** `τ_t = [t* = t]` for every `t ∈ T`.
- **(I2)** If `t* ≥ 1`, letting `s_lo = s_bus mod 2^{w_{t*}}`, either `s_lo = r*` (unshifted), or `s_lo = r* + 2^j`
  for some `j ∈ P_{t*}` with `j < w_{t*}` such that `C(p, t*) ≤ r* < 2^j` and the forced-take chain invariant
  holds along `(p − u, t* − u)` until `t* − u = 1` or bit `j` is dropped; moreover, whenever
  `r4b_msb_only[t*] = (w_{t*} − 1, C(p, t*))`, bit `s_{w_{t*} − 1} = [r* ≥ C(p, t*)]`.
- **(I3)** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}`.

*Proof.* Base `p = m − 1` is immediate (`t* = k`, `τ_k = 1`, `s_bus = r* = s_0 ∈ [0, C(m, k)) = I_k`, `P_k = ∅`).
Assume (I1)–(I3) hold at step `p`; we verify each rule preserves correctness and (I1)–(I3) to `p − 1`:
- **Bus trim:** For `t* ≥ 1`, `r* < C(p + 1, t*) ≤ 2^{b_p}`; reducing `s` mod `2^{b_p}` preserves `r*` and drops any
  shift `2^j` with `j ≥ b_p`. `mod_iv_c` computes an exact superset of `{x mod 2^{b_p} : x ∈ I_{t*}}`, preserving (I3).
- **Exactness of `c_{w_{t*}} = [r* ≥ C(p, t*)]`:** Let `c = C(p, t*)`, `cap = C(p + 1, t*)`, `w = w_{t*}`.
  - *No skips, `s_lo = r*`:* `r* + (2^{w+1} − c) ≥ 2^{w+1} ⇔ r* ≥ c`, so the ripple carry-out `c_w = [r* ≥ c]`.
  - *Pending shift `s_lo = r* + 2^j` (`j ∈ P_{t*}`):* Since `P_{t*} ≠ ∅`, Rule 3 is disabled. By (I2), `c ≤ r* < 2^j`,
    so `r* + 2^j ≥ c` AND `(r* + 2^j) < 2^{j+1} ≤ 2^w`, hence the ripple carry-out on `s_lo` is `1 = [r* ≥ c]`, and
    all low carries `c_0, …, c_j` depend only on `(r* + 2^j) mod 2^j = r* mod 2^j`, matching the unshifted carries.
  - *`only_msb_ge` (`r4b_msb_only[t*] = (w − 1, c)`):* By (I2), `s_{w−1} = [r* ≥ c]` directly, and low carries `j < r_{t*}`
    are computed normally without omission.
  - *Rule 3 (cap-prefix carry omission at bit `j ≥ r_{t*}` with `P_{t*} = ∅`, `k_j = 1`, `c_j = 0`, and
    `hi_j = (c & ¬(2^{j+1} − 1)) | 2^j ≥ cap`):* Here `s_lo = r* < cap`, and since `c_j = 0, k_j = 1`, `j > v_2(c)` so
    `k_u = 1 − c_u` for all `u ≥ j`. Compare the upper prefixes `r*_hi = r* >> (j + 1)` and `c_hi = c >> (j + 1)`:
    (i) if `r*_hi > c_hi`, at the highest differing bit `h > j` we have `r*_h = 1, c_h = 0, k_h = 1`, which forces
    carry `1` out of bit `h` and propagates `1` to `c_w = 1 = [r* ≥ c]` independently of `c_{j+1}`;
    (ii) if `r*_hi = c_hi`, then `r*_j` must be `0` (else `r* ≥ hi_j ≥ cap`, contradicting `r* < cap`), so
    `c_j ∨ r*_j = c_j` identically;
    (iii) if `r*_hi < c_hi`, at the highest differing bit `h > j` we have `r*_h = 0, c_h = 1, k_h = 0`, which forces
    carry `0` out of bit `h` (since `0 + 0 + carry_in ≤ 1`) and propagates `0` to `c_w = 0 = [r* ≥ c]` independently
    of `c_{j+1}`. Since `j ≥ r_{t*}`, Rule 2 never reads `c_u` for `u ≥ r_{t*}`, so Rule 3 preserves all outputs.
- **Soundness of Rule 5 (guard omission):** Fix `t ≠ t*` with `can_omit = True`. By (I3), `s_bus ∈ I_{t*}`, so
  `x = s_bus mod 2^{w_t} ∈ I_{t*} mod 2^{w_t}`:
  - Under clause (a) without `only_msb_ge`: setting every skipped bit in `M_skip` to `0` yields `x' = x & ¬M_skip`,
    and since skipping an OR gate `c_{j+1} = c_j` acts identically to forcing input `s_j = 0` at every `j ∈ M_skip`,
    the carry chain computes `[x' ≥ C(p, t)]`. Because `_max_masked_on_interval` computes the exact maximum of
    `u & ¬M_skip` on every interval `[a, b]` (by checking `b` and every prefix-cleared candidate with a `1→0` bit
    flip above `a`), `max(x') < C(p, t)` implies `c_{w_t} = 0` on every execution in state `t*`. Under `only_msb_ge`,
    `max(x) < 2^{w_t − 1}` implies `s_{w_t − 1} = 0`. Thus `ι_t = 0` identically for `t ≠ t*`.
  - Under clause (b) (`t = 1`, `t* ≥ 1`): if `C(p, t*) = 0`, then `ι_{t*} = τ_{t*} = 1` unconditionally; otherwise
    `C(p, t*) ≤ C(p, 1)` and `w_{t*} ≥ w_1`. If `t*` has a pending shift, (I2) already gives `r* ≥ C(p, t*)`; if
    `t*` is unshifted, `c_{w_1} = 1` implies `r* = s_bus mod 2^{w_{t*}} ≥ x ≥ x & ¬M_skip ≥ C(p, 1) ≥ C(p, t*)`.
    In both cases `c_{w_1} = 1 ⇒ r* ≥ C(p, t*) ⇒ ι_{t*} = 1`, so `ι_1` can never turn `v'_p` from `0` to `1`
    falsely; `t = 1` never modifies `s` (Rule 1); and since `τ_1 = 0` by (I1) (as `r5b_fired = False` for all
    `D ≥ 5`), `stay_1 = τ_1 ∧ ¬ι_1 = 0` identically.
  Hence `v'_p = [p ∈ S']`, `ι_t = [t* = t ∧ p ∈ S']` for all `t ≥ 2`, and `τ'_t = [t*' = t]` (preserving (I1)).
- **Exactness of Rules 1, 2, 4b, `only_msb_ge`, and interval updates (preserving (I2)–(I3)):**
  When `t* ≥ 2` and `p ∈ S'` (`ι_{t*} = 1`, `r* ≥ c = C(p, t*)`), the true new residual is `y = r* − c < C(p, t* − 1) ≤ 2^{r_{t*}}`,
  so only bits `j < min(b_{p−1}, w_{t*}, r_{t*})` are ever read at steps `≤ p − 1` (Rules 1–2). At every non-folded
  bit `j`, `s_j ⊕ (c_j ⊕ k_j) = (r* + neg)_j = y_j` (since `c_j` matches the unshifted carry even if a higher pending
  shift `j_1 ≥ r_{t*}` or same-bit shift `j_1 = j` with `k_j = 1` is active: note `j_1 = j` with `k_j = 1` only adds
  `2^j`, so bit `j` was `1` in `r* + 2^j`, `c_j` is unchanged, and flipping by `c_j ⊕ 1` when `c_j = 0` or leaving
  when `c_j = 1` cancels/preserves exact bit `j`). At a Rule-4b folded bit `j`:
  - If true carry `c_j = 1`, replacing `c_j` by `1` is exact (`y'_j = y_j`).
  - If true carry `c_j = 0`, then `r* mod 2^j < c mod 2^j = low`, so `r* ≥ c` forces `r* ≥ s_min = (c & ¬(2^j − 1)) + 2^j`.
    Because `_check_multistep_r4b` checks `s_min + 2^j ≥ cap > r*`, we have `r* ∈ [s_min, min(cap − 1, s_min + low − 1)]`,
    so `y = r* − c ∈ [lo, hi]` with `hi < 2^j` (hence `y_j = 0`). Replacing `c_j = 0` by `1` flips bit `j` from `0` to `1`,
    producing `y' = y + 2^j` with `y' mod 2^j = y mod 2^j`, and `_check_multistep_r4b` explicitly verifies the forced-take
    chain `C(p − u, t* − u) ≤ lo_u ≤ y_u ≤ hi_u < 2^j` at every step until `t* − u = 1` or bit `j` is trimmed!
  - Furthermore, when `r4b_msb_only[t* − 1]` is set (`j = r_{t*} − 1`, `P_{t*} = ∅`, no stay transition into `t* − 1`,
    and `c' = s_min − c = 2^j − low = C(p − 1, t* − 1)`):
    (i) if `c_j = 0` (shifted), `y' = y + 2^j` has bit `j` equal to `1` and `y ≥ s_min − c = c'`, so `y'_j = 1 = [y ≥ c']`;
    (ii) if `c_j = 1` and `r* >> j = c >> j`, then `y = (r* mod 2^j) − low < 2^j − low = c'` and `y < 2^j`, so
    `y'_j = y_j = 0 = [y ≥ c']`;
    (iii) if `c_j = 1` and `r* >> j = (c >> j) + 1` (the only other possibility since `s_min + 2^j ≥ cap > r*`), then
    `y = 2^j + ((r* mod 2^j) − low) ≥ 2^j > c'`, so `y'_j = y_j = 1 = [y ≥ c']`.
    Thus `y'_j = [y ≥ c']` holds identically across all three cases!
  - Finally, `new_bus_iv` is built by `split_blocks_c` and `merge_iv_c`, which preserve every reachable stay value
    `s_bus` (`lo ≤ c − 1`) and every reachable take value `(r − c) mod 2^{rem_w}` together with all active shift images
    `+2^{sj}`, only ever widening via sound interval/block hulls. Thus (I2) and (I3) hold at step `p − 1`. ∎

`costs.small_case_test()` exhaustively verifies both functional correctness and invariants (I1)–(I3) via
`check_unrank_invariant(m, k)` on all 10 `UNRANK_SMALL_CASES` covering 100% of rule-level branches
(`branch_coverage_report`, `missing == []`) fired across `PARAMS = [5, 7, 9, 11]`, and exhaustively verifies
`build_query(5)` on all `126 × 512 = 64,512` valid `(s, z)` pairs.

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
