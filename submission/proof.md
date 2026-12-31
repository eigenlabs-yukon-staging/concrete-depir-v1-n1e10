# Direct-Sum Half-Space FD + K₃ Triangle Pair-Singleton PIR (`fd-halfspace-tri`, `S ≤ 2n`) at n = 10^10

> Written against `rules.md` revision 6.4, sections 2 to 8. Combining the half-space complement-folded
> finite-difference PIR scheme (`fd-halfspace-4KiB`, Theorem 1, `m = 2D − 1`, odd `D ≥ 5`, perfect correctness
> and perfect privacy) with the `K_3` triangle pair-singleton PIR scheme (`tri-xor`, Theorem 2, `B = 2^q·w`,
> even `k ≥ 128`, perfect correctness and exact privacy error `2^{-k}`) via a `rules.md` §5.3 direct sum yields
> an exact candidate at `n = 10^{10}` (`7 × m17D9 + 45,002 × tri_q0_k128`) with storage
> `S = 19,456,262,144 ≤ 2.0n` and server work `W = 2,211,840,224`. Every cost below is exact.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` outside `0 ≤ b ≤ a`).
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m − 1}`. All bit arithmetic is over F₂: `⊕` is XOR, `∧` is AND,
`∨` is OR. A trit `v ∈ {0, 1, 2}` is encoded in standard 2-bit unsigned binary LSB-first as `(v_0, v_1) ∈ {(0, 0), (1, 0), (0, 1)}`.

## 0. The theorems

**Theorem 1 (`fd-halfspace-4KiB`).** Let `D ≥ 5` be an odd integer, put `m = 2D − 1` and `r = (D − 1) / 2`, and define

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

and, for the client, `G_Q = Q(D)` (the exact gate count of `build_query(D)` of §1A.4.3) and
`G_R = Σ_{s=2..r} C(m, s) + 2·Pyr(D) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1)`.

**Theorem 2 (`tri-xor`).** Let `q ≥ 0` be any integer, put `M = 2^q` and `B = M·w = 2^{q + 15}`, and let `k ≥ 128`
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

and exact client gate counts `G_Q = 5·k + 9`, `G_R = 5·B − 3`.

**Corollary (Headline direct-sum candidate `7 × m17D9 + 45,002 × tri_q0_k128` at `n = 10^{10}`, `S ≤ 2n`).**
Applying `rules.md` §5.3 (`direct_sum`) with `a = 7` copies of `X = m17D9` (`D = 9, m = 17, r = 4`,
`n_X = 796,590,080`, `kc = kp = perfect`) and `b = 45,002` copies of `Y = tri_q0_k128` (`q = 0, k = 128`,
`n_Y = 98,304`, `kc = perfect, kp = 128`) covers `7·796,590,080 + 45,002·98,304 = 10,000,007,168 ≥ 10^{10}` bits,
has `ε_c = max(0, 0) = 0` and `ε_p = 0 + 2^{-128} = 2^{-128} ≤ 2^{-128}`, satisfies
`5·10^9 ≤ S = 19,456,262,144 ≤ 2·10^{10} = 2.0n`, and achieves exact scored costs:

    W = 2,211,840,224,
    S = 19,456,262,144,
    C = 2,211,840,019,
    L = 10,322,653,554,
    P = 108,986,433,536.

## 1A. Scheme & proofs for Theorem 1 (`fd-halfspace-4KiB`)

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

### 1A.2 Correctness (`fd-halfspace-4KiB`)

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

### 1A.3 Privacy (`fd-halfspace-4KiB`)

Server `j`'s stored data `DS_j` does not depend on `i`, and `Answer_j` uses no server coins. For every fixed `i`
(hence fixed `S`), `q_1 = z` is uniform on `{0, 1}^m` and `q_2 = z ⊕ 1_S` is a bijection on `{0, 1}^m` and hence
uniform on `{0, 1}^m`. Privacy is **perfect** (`ε_p = 0`). ∎

### 1A.4 Circuits, exact gate counts, and §5 no-padding proof

#### 1A.4.1 Preprocessing: `G_P,j = w·Z(m, D)`, `S_j = w·2^{m−1}`

For each copy `u ∈ [w]`, the standard subset zeta transform (Yates DP over coordinates `p = 0, …, m − 1`) starts
with `f_u(1_T) = a^u_T` for `|T| = D` and `0` elsewhere, and at step `p` updates `f[y] ← f[y] ⊕ f[y ⊕ e_p]` only
when both `y` and `y ⊕ e_p` are reachable from some `|T| = D` via steps `0..p − 1`. Because adding coordinate
bits only increases Hamming weight, every non-zero intermediate and final entry has `|y| ≥ D`; zero gates ever
touch `{y : |y| < D}`, and the final non-zero entries are precisely `{f_u(y) : |y| ≥ D}` (placed directly at block
`φ(y)` by wiring). At step `p`, the number of non-zero XOR gates is
`Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1)·(2^p − V(p, D − t))`, summing to `Z(m, D)` per copy and `w·Z(m, D)`
total. Every stored block in `[0, 2^{m − 1})` is read with positive probability `V(m, r) / 2^{m−1}`, so zero stored
bits are padding (§5 kind 1).

#### 1A.4.2 Answer: `G_A,j = 2·(m − 1)`, `R_j = B_j = V(m, r)`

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

#### 1A.4.3 Query: `G_Q = Q(D)`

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
- **Exactness of Rules 1, 2, 4b, `only_msb_ge`, at-most-one-active-shift, and interval updates (preserving (I2)–(I3)):**
  First, observe that at any step `(p, t)` with `rem_cap = C(p, t − 1) = cap − c > 1` (`rem_w = ⌈log₂ rem_cap⌉`, so
  `2^{rem_w − 1} < rem_cap`), **at most one bit `j` can ever satisfy `_check_multistep_r4b(p, t, j, c, cap)` — namely
  `j = rem_w − 1`**. Proof: `_check_multistep_r4b` requires `low = c mod 2^j > 0` and `s_min + 2^j ≥ cap`, where
  `s_min = (c & ¬(2^j − 1)) + 2^j = c − low + 2^j < c + 2^j`. Hence `c + 2^{j+1} > s_min + 2^j ≥ cap = c + rem_cap > c + 2^{rem_w − 1}`,
  giving `2^{j+1} > 2^{rem_w − 1}` and therefore `j ≥ rem_w − 1`; since the loop only inspects `j < min(w_t, rem_w) ≤ rem_w`,
  `j = rem_w − 1` is the unique candidate.

  Now assume `t* ≥ 2` and `p ∈ S'` (`ι_{t*} = 1`, `r* ≥ c = C(p, t*)`), so the true new residual is
  `y = r* − c < C(p, t* − 1) ≤ 2^{r_{t*}}` (and only bits `j < min(b_{p−1}, w_{t*}, r_{t*})` are read at steps `≤ p − 1`,
  justifying Rules 1–2). By (I2), at the start of step `p` there is **at most one** active shift on the current execution:
  either `s_lo = r*` (unshifted) or `s_lo = r* + 2^{j_1}` for a single `j_1 ∈ P_{t*}` with `j_1 < w_{t*}` and
  `0 < c ≤ r* < 2^{j_1}` (so the stay branch cannot occur and `ι_{t*} = 1` unconditionally). We check both cases and
  show the single-active-shift invariant (I2) and sound interval containment (I3) hold at `p − 1`:

  - **Case 1 (unshifted, `s_lo = r*`, or dropped old shift `s_lo = r* + 2^{j_1}` with `j_1 ≥ r_{t*}`):**
    For every updated bit `j < min(b_{p−1}, w_{t*}, r_{t*})`, we have `j < r_{t*} ≤ j_1` (whenever `j_1` exists), so
    `s_lo mod 2^{r_{t*}} = r* mod 2^{r_{t*}}`, whence physical bit `s_j = r*_j` and physical carry `c_j(s_lo) = c_j(r*)`
    both match the unshifted subtraction `y = r* − c` identically! Any old shift `j_1 ≥ r_{t*}` vanishes modulo `2^{r_{t*}}`
    at `p − 1` (since `w_{t* − 1} ≤ r_{t*} ≤ j_1`).
    - At every non-folded bit `j`: `ns[j] = s_j ⊕ (c_j(s_lo) ⊕ k_j) = r*_j ⊕ c_j(r*) ⊕ k_j = y_j`.
    - At the unique possible Rule-4b folded bit `j = r_{t*} − 1` (eligible under `j_1 ≥ r_{t*}` since `j = r_{t*} − 1 < j_1`):
      - If `c_j(r*) = 1`, replacing `c_j` by `1` computes `ns[j] = y_j` identically (no new shift created).
      - If `c_j(r*) = 0`, then `r* mod 2^j < c mod 2^j = low`, so `r* ≥ c` forces `r* ≥ s_min = (c & ¬(2^j − 1)) + 2^j`.
        Because `_check_multistep_r4b` verifies `s_min + 2^j ≥ cap > r*`, we have `r* ∈ [s_min, min(cap − 1, s_min + low − 1)]`,
        so `y = r* − c ∈ [lo, hi]` with `hi < 2^j` (hence `y_j = 0`). Replacing `c_j = 0` by `1` flips bit `j` from `0` to `1`,
        producing `s'_lo = y + 2^j` (a **single** active shift `j ∈ P'_{t* − 1}` with `j < r_{t*}`), and `_check_multistep_r4b`
        verifies the forced-take chain `C(p − u, t* − u) ≤ lo_u ≤ y_u ≤ hi_u < 2^j` at every step until `t* − u = 1` or
        bit `j` is dropped (`r_{t* − u} ≤ j`).
    - Moreover, when `r4b_msb_only[t* − 1]` is set (`j = r_{t*} − 1`, `P_{t*} = ∅`, no stay transition into `t* − 1`,
      and `c' = s_min − c = 2^j − low = C(p − 1, t* − 1)`):
      (i) if `c_j = 0` (shifted), `s'_lo = y + 2^j` has bit `j` equal to `1` and `y ≥ s_min − c = c'`, so `s'_j = 1 = [y ≥ c']`;
      (ii) if `c_j = 1` and `r* >> j = c >> j`, then `y = (r* mod 2^j) − low < 2^j − low = c'` and `y < 2^j`, so `s'_j = y_j = 0 = [y ≥ c']`;
      (iii) if `c_j = 1` and `r* >> j = (c >> j) + 1` (the only remaining case since `s_min + 2^j ≥ cap > r*`), then
      `y = 2^j + (r* mod 2^j) − low ≥ 2^j > c'`, so `s'_j = y_j = 1 = [y ≥ c']`.

  - **Case 2 (retained old shift `s_lo = r* + 2^{j_1}` with `j_1 < r_{t*}`):**
    Here `0 < c ≤ r* < 2^{j_1}`, so `y = r* − c < r* < 2^{j_1}` (hence `y_u = 0` for all `u ≥ j_1`), `r*_u = c_u = 0` for
    all `u ≥ j_1`, and since `c > 0` has a `1`-bit below `j_1`, two's complement `neg = 2^{w_{t*} + 1} − c` has `k_u = 1`
    for **every** `u ≥ j_1`! Furthermore, `r* ≥ c` with `r*, c < 2^{j_1}` means `r* − c` has no borrow out of bit `j_1 − 1`,
    so the carry into bit `j_1` is `c_{j_1}(s_lo) = c_{j_1}(r*) = 1`; at bit `j_1`, `s_{j_1} = 1, k_{j_1} = 1, c_{j_1} = 1`
    outputs carry `1`, and every subsequent bit `u > j_1` has `k_u = 1` (OR carry gate), so `c_u(s_lo) = 1` for **every**
    `u ≥ j_1`! Now check every updated bit `j < min(b_{p−1}, w_{t*}, r_{t*})`:
    - *Bits `j < j_1`:* Since `j_1 < r_{t*}`, the unique Rule-4b candidate `r_{t*} − 1` satisfies `r_{t*} − 1 ≥ j_1 > j`,
      so `j` is never folded; `s_j = r*_j` and `c_j(s_lo) = c_j(r*)`, giving `ns[j] = y_j = (y + 2^{j_1})_j`.
    - *Bit `j = j_1`:* Here `s_{j_1} = 1`, `k_{j_1} = 1`, `c_{j_1}(s_lo) = 1`, and `y_{j_1} = 0`. Whether `(t*, j_1)` uses
      normal update (`flip = ι_{t*} ∧ ¬c_{j_1} = 0`) or a Rule-4b fold (allowed at `j = j_1` only when `k_{j_1} = 1`, which
      emits no update), we get `ns[j_1] = s_{j_1} = 1 = (y + 2^{j_1})_{j_1}` identically!
    - *Bits `j > j_1`:* Rule 4b is blocked by `rule4b_pend_skip` (neither `j_1 ≥ r_{t*}` nor `j_1 = j` holds). Normal
      update runs with `s_j = 0` (as `s_lo = r* + 2^{j_1} < 2^{j_1 + 1} ≤ 2^j`), `k_j = 1`, and `c_j(s_lo) = 1`, giving
      `flip = 1 ∧ ¬1 = 0` and `ns[j] = 0 = y_j = (y + 2^{j_1})_j` identically!
    Hence `s'_bus mod 2^{r_{t*}} = y + 2^{j_1}` — retaining the **exact same single shift** `j_1 ∈ P'_{t* − 1}`, with no
    second shift ever added, and preserving the forced-take chain invariant along `(p − 1, t* − 1)`.

  - **Sound interval propagation (`new_bus_iv`, preserving (I3)):**
    For a stay transition (`r* < c`, which by (I2) only occurs on an unshifted execution `s_lo = r*`, since any active
    shift satisfies `r* ≥ c`), the bus is unchanged and `split_blocks_c` retains `[lo, min(hi, c − 1)]` in every
    `2^{w_{t*}}`-block. For a take transition from `t + 1` to `t`, write `s_bus = off + s_lo` (`s_lo = s_bus mod 2^{w_{ab}}`).
    Because `hi_cap = 2^{w_{ab}} − 1` whenever `P_{t+1} ≠ ∅` (and `cap_{ab} − 1` when `P_{t+1} = ∅`), `s_lo ∈ [c_{ab}, hi_cap]`
    always lies in `[slo, shi]`. Bits `≥ r_{ab}` of `s_bus` are untouched, while on bits `< r_{ab}` (`sr = 2^{r_{ab}}`),
    letting `s'_lo = s'_bus mod sr` (whenever `(rhi − rlo) ≥ sr` or `ylo > yhi`, `_shift_blk` returns the full block
    `[(off_r, off_r + sr − 1)]`, which trivially contains `s'_lo`; otherwise):
    - If `s_lo = r*` (unshifted) or `s_lo = r* + 2^{j_1}` with `j_1 ≥ r_{ab}` (dropped, so `2^{j_1} ≡ 0 mod sr`):
      `(s_lo − c_{ab}) mod sr = (r* − c_{ab}) mod sr = y`, so `s'_lo = y` (no new fold) lies in `[(off_r + ylo, off_r + yhi)]`,
      and `s'_lo = y + 2^{sj}` (new fold at `sj ∈ shifts_in`, where `y + 2^{sj} < sr`) lies in
      `[(off_r + min(sr − 1, ylo + 2^{sj}), off_r + min(sr − 1, yhi + 2^{sj}))]`.
    - If `s_lo = r* + 2^{j_1}` with `j_1 < r_{ab}` (retained): by Case 2, `s'_lo = (r* − c_{ab}) + 2^{j_1} = (s_lo − c_{ab}) mod sr`
      (since `0 ≤ r* − c_{ab} < 2^{j_1}` and `2^{j_1 + 1} ≤ sr`), which already lies in the base image `[(off_r + ylo, off_r + yhi)]`!
    `split_blocks_c` and `merge_iv_c` only ever widen via sound block/interval hulls, so `s'_bus ∈ new_bus_iv[t*']`.
    Thus (I2) and (I3) hold at step `p − 1`. ∎

`costs.small_case_test()` exhaustively verifies both functional correctness and invariants (I1)–(I3) via
`check_unrank_invariant(m, k)` on all 10 `UNRANK_SMALL_CASES` covering 100% of rule-level branches
(`branch_coverage_report`, `missing == []`) fired across `PARAMS = [5, 7, 9, 11]`, and exhaustively verifies
`build_query(5)` on all `126 × 512 = 64,512` valid `(s, z)` pairs.

#### 1A.4.4 Reconstruct: `G_R = Σ_{s=2..r} C(m, s) + 2·Pyr(D) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1)`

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
  `y_1 = q_1 ⊕ 1_E` and `y_2 = q_2 ⊕ 1_E` disagree; hence choosing two distinguishing `D`-subsets `T_1 ⊆ y_1` (with `T_1 ⊈ y_2`) and `T_2 ⊆ y_2` (with `T_2 ⊈ y_1`),
  linear combinations of `x^{(T_1, u)}` and `x^{(T_2, u)}` independently set `(A_{1, E, u}, A_{2, E, u})` to all
  four pairs in `{0, 1}^2` when `h_{1, E} = h_{2, E} = 1`,
  and `(h_{j, E}, A_{j, E, u})` takes all four pairs in `{0, 1}^2` (with `h_{j, E} = 0, A_{j, E, u} = 1` realized by
  `|y_j| < D` and `x = x^{(T, u)}` for `T ⊆ ¬y_j`). For `acc_u^{(t)} = acc_u^{(t−1)} ⊕ M_{E_t, u}` (`t ≥ 1`),
  honest executions realize all four pairs `(0, 0)` (`x = 0`), `(0, 1)` (`E_t ⊆ S`, `z = 1_S ⊕ 1_{E_t}`,
  `x = x^{(S, u)}`), `(1, 0)` (`E_t ⊈ S`, `z = 1_S`, `x = x^{(S, u)}`), and `(1, 1)` (`E_t ⊆ S`, `K ⊆ [m] \ S`
  with `|K| = |E_t|`, `z = 1_S ∨ 1_K`, `x = x^{((S \ E_t) ∪ K, u)}`, giving `g_{2, E} = 0` for all `E` and
  `M_{E, u} = [E ⊆ E_t]`, so `acc_u^{(t−1)} = (2^{|E_t|} − 1) mod 2 = 1` and `M_{E_t, u} = 1`).
- *Multiplexer tree `M(w, 1)`:* Setting `z = 1_S` makes `acc_u = a^u_S` independently across all `u ∈ [w]`.


## 1B. Scheme & proofs for Theorem 2 (`tri-xor`)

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

### 1B.2 Correctness (`tri-xor`)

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

### 1B.3 Privacy (`tri-xor`)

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

### 1B.4 Circuits, exact gate counts, and §5 no-padding proof

#### 1B.4.1 Preprocessing: `G_P,1 = 3·B`, `G_P,2 = 0`

Server 2 stores `x` as `(A, B_part, C_part)` by wiring (`G_P,2 = 0`). Server 1 computes `P_{0, u} = B_{part, u} ⊕ C_{part, u}`,
`P_{1, u} = A_u ⊕ C_{part, u}`, `P_{2, u} = A_u ⊕ B_{part, u}` for each `u ∈ [B]` (`3·B` distinct XOR gates, zero
merges, zero standalone NOTs). Every stored bit of `DS_1` and `DS_2` is read with probability `≥ Q / 2^k > 0` and
feeds `Reconstruct` (`U_j = B`), so zero stored bits are padding (§5 kind 1).

#### 1B.4.2 Query: `G_Q = 5·k + 9`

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

#### 1B.4.3 Answer: `G_A,1 = G_A,2 = 0`, `R_j = B_j = M = 2^q`

Both query wires `b_0, b_1` of `q_j` are non-constant, non-duplicate, and directly feed address bit `q` and bit `q + 1`
of every read node (`rules.md` §5 kind 2). The `M` read nodes address distinct blocks `idx_j·M + 0, …, idx_j·M + M − 1`
(zero static duplicate reads, §5 kind 4), and every bit of all `M` fetched blocks is wired directly to `a_j` (`U_j = C_a,j = B`).

#### 1B.4.4 Reconstruct: `G_R = 5·B − 3`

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


## 5. Exact evaluation of headline direct sum at `n = 10^{10}` (`rules.md` §5.3)

Take `X = m17D9` (`D = 9, m = 17, r = 4`, `C(17, 9) = 24,310`, `n_X = 32,768 · 24,310 = 796,590,080`,
`S_X,j = 32,768 · 2^{16} = 2,147,483,648`, `V(17, 4) = 3,214`, `R_X,j = B_X,j = 3,214`,
`U_X,j = C_a,X,j = 105,316,352`, `G_A,X,j = 32`, `Z(17, 9) = 371,034`, `G_P,X,j = 12,158,042,112`, `C_q,X,j = 17`,
`G_Q,X = Q(9) = 1,136`, `Pyr(9) = 9,986`, `G_R,X = 421,360,535`, `kc = p, kp = p`) with `a = 7`, and
`Y = tri_q0_k128` (`q = 0, k = 128, n_Y = 98,304`, `S_Y,1 = S_Y,2 = 98,304`, `R_Y,j = B_Y,j = 1`,
`U_Y,j = C_a,Y,j = 32,768`, `G_A,Y,j = 0`, `G_P,Y,1 = 98,304`, `G_P,Y,2 = 0`, `C_q,Y,j = 2`,
`G_Q,Y = 649`, `G_R,Y = 163,837`, `kc = p, kp = 128`) with `b = 45,002`:
- Coverage: `7 · 796,590,080 + 45,002 · 98,304 = 5,576,130,560 + 4,423,876,608 = 10,000,007,168 ≥ 10^{10}`.
- Alignment: both `S_X,j` and `S_Y,j` are exact multiples of `w = 32,768` (zero alignment gap).
- Per-server totals:
  - `S_1 = S_2 = 7 · 2,147,483,648 + 45,002 · 98,304 = 15,032,385,536 + 4,423,876,608 = 19,456,262,144` (`1.9456n ≤ 2.0n`),
  - `R_1 = R_2 = 7 · 3,214 + 45,002 · 1 = 67,500`, `G_A,1 = G_A,2 = 7 · 32 = 224`,
  - `W = 32,768 · 67,500 + 224 = 2,211,840,224`,
  - `C_q,j = 17 + 2 = 19`, `C_a,j = 7 · 105,316,352 + 45,002 · 32,768 = 2,211,840,000`, `C = 2,211,840,019`,
  - `G_P,1 = 7 · 12,158,042,112 + 45,002 · 98,304 = 89,530,171,392`, `G_P,2 = 85,106,294,784`,
  - `P = S_1 + G_P,1 = 19,456,262,144 + 89,530,171,392 = 108,986,433,536`.
- Client gates (`rules.md` §5.3 using `reference_circuits.py`):
  - `D(10^{10}, 796,590,080) = 203`, `E(10^{10}, 5,576,130,560) = 35`, `D(10^{10}, 98,304) = 88`,
  - `Sel(X, 7) = 7 · 421,360,535 + 3 · 6 = 2,949,523,763`,
  - `Sel(Y, 45,002) = 45,002 · 163,837 + 3 · 45,001 = 7,373,127,677`,
  - `L = 1,136 + 649 + 203 + 35 + 88 + 2,949,523,763 + 7,373,127,677 + 3 = 10,322,653,554`.
- Error bounds: `ε_c = max(0, 0) = 0`, `ε_p = 0 + 2^{-128} = 2^{-128} ≤ 2^{-128}`.

## 6. Native points & nominations

`costs.py` declares `m9D5`, `m13D7`, `m17D9`, `m21D11`, and `tri_q0_k128`, and nominates the direct sum
`7 × m17D9 + 45,002 × tri_q0_k128` at `n = 10^{10}`.

## 7. Relation to published work

- **Source.** Combines our accepted `fd-halfspace-4KiB` (`e6afb18a`, building on Henzinger–Ragavan odd-degree
  finite-difference PIR) and our accepted `tri-xor` (`6d71ef83`, `K_3` triangle pair-singleton PIR).
- **What is new here.** Because `fd-halfspace-4KiB` has perfect privacy (`ε_p = 0`) and `tri-xor` has exact
  privacy error `2^{-128}`, their `rules.md` §5.3 direct sum satisfies `ε_p = 0 + 2^{-128} = 2^{-128}` while
  interpolating cleanly between `(S = 2.792n, W = 1.369B)` and `(S = 1.000n, W = 3.333B)` to hit `S = 1.9456n ≤ 2.0n`
  at `W = 2,211,840,224` — beating our previous `S ≤ 2.0n` record (`parity-xor`, `2,500,159,774`, `9bb91d47`) by
  **`11.53%`** on `W`, **`11.53%`** on `C`, and **`31.19%`** on `L`!
