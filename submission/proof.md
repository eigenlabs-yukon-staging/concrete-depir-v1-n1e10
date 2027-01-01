# Half-space FD + triangle PIR with one-hot triangle reconstruction (`fd-halfspace-tri-kp`) at n = 10^10

> Rules revision 6.4. Theorem 1 is the `fd-halfspace-4KiB` finite-difference scheme exactly as stated, built and tested in the
> earlier submission it comes from (its text, construction and code are reproduced unchanged below). Theorem 2 is the
> triangle pair-XOR scheme proved as one native point per size with a two-level one-hot reconstruction circuit
> (about 2 gates per received bit instead of 3). Because the nominated direct sums use a single copy of the
> Theorem 2 point, `Sel(Y, 1) = G_R,Y`, and the client work drops by 14–20% against the earlier direct sums that used
> tens of thousands of copies of a one-block triangle point, with W, S, C, P equal or lower.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` outside `0 ≤ b ≤ a`).
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m − 1}`. All bit arithmetic is over F₂: `⊕` is XOR, `∧` is AND,
`∨` is OR. A trit `v ∈ {0, 1, 2}` is encoded in standard 2-bit unsigned binary LSB-first as `(v_0, v_1) ∈ {(0, 0), (1, 0), (0, 1)}`.

Additional notation for Theorem 2 (from the one-hot submission): $[P]$ is 1 if $P$ holds and 0 otherwise. Indices are 0-based. $X[a, b)$ is the substring of positions
$a, \dots, b-1$. $\ell = \max(1, \lceil \log_2 n_0 \rceil)$ is the index width (`index_width`). For a $b$-bit one-hot
decoder define

$$\mathrm{Dec}(1) = 0, \qquad \mathrm{Dec}(b) = 2^b + \mathrm{Dec}(\lceil b/2\rceil) + \mathrm{Dec}(\lfloor b/2\rfloor)\ (b \ge 2),$$

so $\mathrm{Dec}(15) = 32768 + \mathrm{Dec}(8) + \mathrm{Dec}(7) = 32768 + 288 + 180 = 33236$.
$D(n, m)$ denotes the reference divider count of rules §5 (`divmod_constant`, checker 6.3-fix9), whose closed form is
restated in costs.py as `D_ref` and checked there against the built circuit.

(The two-argument $D(n, m)$ is this divider count; the single letter $D$ in Theorem 1 is the polynomial degree.)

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

**Theorem 2 (tri-kp).** Let $w = 32768$ ($\beta = 15$), integers $T \ge 1$, $0 \le R \le w/2$, and an even
integer $k \ge 128$. Put $n_0 = 3wT + 2R$, $\tau = [R \ge 1]$, $J = T + \tau$. The scheme of §1B.1–§1B.4 (Theorem 2)
serves databases of $n_0$ bits with perfect correctness ($\varepsilon_c = 0$) and privacy error exactly
$\varepsilon_p = 2^{-k}$ for each server (declared `kp = k`), with

| quantity | server 1 | server 2 |
|---|---|---|
| $S_j$ | $3wT + R$ | $3wT + R$ |
| $R_j = B_j$ | $T + \tau$ | $T + \tau$ |
| $U_j$ | $wT + R$ | $wT + R$ |
| $G_{A,j}$ | $0$ | $0$ |
| $G_{P,j}$ | $3wT$ | $0$ |
| $C_{q,j}$ | $2$ | $2$ |
| $C_{a,j}$ | $wT + R$ | $wT + R$ |

$$G_Q = D(n_0, 3w) + 4k + 7, \qquad G_R = \mathrm{Dec}(\beta) + 4wT + \tau\,(4R - 1) + 3\,(J - 1).$$

**Corollary 1 (direct sum `7 × m17D9 + 1 × triKP_T45002_R0_k128` at `n = 10^{10}`).** Applying
rules §5.3 (`direct_sum`) with `a = 7` copies of `X = m17D9` (Theorem 1, `n_X = 796,590,080`, perfect/perfect) and
`b = 1` copy of `Y = triKP_T45002_R0_k128` (Theorem 2 with $T = 45002$, $R = 0$, $k = 128$, `n_Y = 4,423,876,608`, kc perfect,
kp = 128) covers `7·796,590,080 + 4,423,876,608 = 10,000,007,168 ≥ 10^{10}`, has `ε_c = 0` and
`ε_p = 0 + 2^{-128}`, and achieves exact scored costs

    W = 2,211,840,224,  S = 19,456,262,144,  C = 2,211,840,019,  L = 8,848,196,223,  P = 108,986,433,536.

Compared with the earlier point `b267be5` (`7 × m17D9 + 45,002 × tri_q0_k128`): W +0.00%, S +0.00%,
C +0.00%, **L -14.28%**, P +0.00%.

**Corollary 2 (direct sum `12 × m13D7 + 1 × triKP_T94862_R0_k128` at `n = 10^{10}`).** Applying
rules §5.3 (`direct_sum`) with `a = 12` copies of `X = m13D7` (Theorem 1, `n_X = 56,229,888`, perfect/perfect) and
`b = 1` copy of `Y = triKP_T94862_R0_k128` (Theorem 2 with $T = 94862$, $R = 0$, $k = 128$, `n_Y = 9,325,314,048`, kc perfect,
kp = 128) covers `12·56,229,888 + 9,325,314,048 = 10,000,072,704 ≥ 10^{10}`, has `ε_c = 0` and
`ε_p = 0 + 2^{-128}`, and achieves exact scored costs

    W = 3,257,073,952,  S = 10,935,926,784,  C = 3,257,073,679,  L = 13,029,443,693,  P = 26,812,219,392.

Compared with the earlier point `1e89920` (`12 × m13D7 + 94,862 × tri_q0_k128`): W +0.00%, S +0.00%,
C +0.00%, **L -19.26%**, P +0.00%.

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


## 1B. Scheme & proofs for Theorem 2 (`tri-kp`)

### 1B.1 Theorem 2: data structures and preprocessing

Split the first $3wT$ database bits into $3T$ blocks $X_b = x[bw, (b+1)w)$, $b < 3T$, grouped in rows: row
$m < T$ consists of the three blocks $X_{3m}, X_{3m+1}, X_{3m+2}$, called parts $0, 1, 2$ of the row. The last $2R$
bits form the tail $x[3wT, 3wT + 2R)$.

* **Server 2** stores $DS_2 = x[0, 3wT) \,\|\, x[3wT + R, 3wT + 2R)$: block $b < 3T$ of $DS_2$ is $X_b$, and block
  $3T$ (present iff $R \ge 1$) holds the second half of the tail in its first $R$ positions. $S_2 = 3wT + R$,
  $G_{P,2} = 0$ (storing is charged in $S$).
* **Server 1** stores, for every row $m$ and part $v \in \{0,1,2\}$, block $3m + v$ equal to the *pair XOR*
  $P_{m,v} = X_{3m + (v+1) \bmod 3} \oplus X_{3m + (v+2) \bmod 3}$ (bitwise), and block $3T$ holds the first half of
  the tail, $x[3wT, 3wT + R)$, in its first $R$ positions. Computing the pair XORs takes exactly $3wT$ XOR gates
  (one per stored pair-XOR bit; the tail is a copy), so $G_{P,1} = 3wT$ and $S_1 = 3wT + R$.

Positions at or beyond $S_j$ in block $3T$ are not stored (they read as zeros, rules §1B.3).

### 1B.2 Theorem 2: query (client)

Input: the $\ell$ index wires $i$ (LSB first) and $k$ coins $z_0, \dots, z_{k-1}$. Procedure `build_query_A`:

1. $(\mathit{qd}, \mathit{rd}) \leftarrow$ `divmod_constant`$(i, 3w)$, the reference divider, verbatim
   ($D(n_0, 3w)$ gates). For $i < n_0$: $j = \lfloor i/3w\rfloor < J$ is the row (or $j = T$ for the tail), and
   $a = \lfloor (i \bmod 3w)/w \rfloor \in \{0,1,2\}$ is the part, given by the two wires $\mathit{rd}_\beta,
   \mathit{rd}_{\beta+1}$ (for tail indices $i \bmod 3w < 2R \le w$, so $a = 0$). The selector wires are the low
   $\lceil \log_2 J\rceil$ bits of $\mathit{qd}$.
2. Coin trit $r = (\sum_u z_u 2^u) \bmod 3$, as two wires in the standard trit encoding
   $0 \mapsto (0,0), 1 \mapsto (1,0), 2 \mapsto (0,1)$ (`build_coin_trit`): for each $t < k/2$ the leaf trit
   $z_{2t} - z_{2t+1} \equiv z_{2t}\cdot 4^t + z_{2t+1}\cdot 2\cdot 4^t \pmod 3$ is
   $(z_{2t} \wedge \neg z_{2t+1},\ \neg z_{2t} \wedge z_{2t+1})$ (2 gates); the $k/2$ leaves are summed mod 3 by a
   balanced tree of $k/2 - 1$ `add3` blocks. Gates: $k + 6(k/2 - 1) = 4k - 6$.
3. `add3`$(a, b)$ for trits $a = (a_0, a_1)$, $b = (b_0, b_1)$: $X_0 = a_0 \oplus b_0$, $X_1 = a_1 \oplus b_1$,
   $s_0 = (X_0 \vee a_1) \wedge \neg X_1$, $s_1 = (X_1 \vee a_0) \wedge \neg X_0$: 6 gates, correct on all 9 valid
   input pairs (checked exhaustively by the tests through every use).
4. $q_1 = $ `add3`$(a, -r)$ where $-r$ is $r$ with its two wires swapped (free), $q_2 = $ `add3`$(a, r)$
   (12 gates), and $\mathit{use} = r_0 \vee r_1 = [r \ne 0]$ (1 gate).

Query to server 1: the two wires of $q_1 = (a - r) \bmod 3$; to server 2: $q_2 = (a + r) \bmod 3$
($C_{q,j} = 2$). Client state: the index wires, the selector wires and $\mathit{use}$.
Total $G_Q = D(n_0, 3w) + (4k - 6) + 12 + 1 = D(n_0, 3w) + 4k + 7$. All $D(n_0, 3w)$ gates of the divider instance are
counted because all feed a used output: with $3w = 2^\beta \cdot 3$ the divider strips the $\beta$ low bits and
divides by 3, its remainder is $(\mathit{rd}_\beta, \mathit{rd}_{\beta+1})$ — both used — and in `divmod_constant`
every carry gate of a step feeds that step's comparison bit $\mathit{ge}$, every $\mathit{ge}$ feeds the step's
remainder update (at least the bit-0 XOR), and every remainder bit feeds the next step, so every divider gate reaches
the final remainder. No gate of steps 2–4 folds: their inputs are coin wires and divider outputs, none of which is a
constant (for $n_0 \ge 3w$ the remainder bits are gate outputs). The gates of the three sub-circuits have
pairwise different inputs, so the builder merges none of them; the small-case test checks the closed form against
the built circuit for 210 parameter sets and at the listed point itself (`query_count_A`).

### 1B.3 Theorem 2: answers

Server $j$ receives the trit $q_j \in \{0,1,2\}$ (2 wires). For every row $m < T$ it has one read node with offset
$q_j$ (two wires, unsigned) and constant base $3m$, reading block $3m + q_j \le 3T - 1$; if $R \ge 1$ it has one read
node at the constant address $3T$. No address arithmetic: $G_{A,j} = 0$. All addresses lie in
$[0, \lceil S_j/w\rceil)$ because $q_j \le 2$ on every execution. The answer is the concatenation of the $T$ blocks
read ($w$ bits each) followed by the first $R$ bits of block $3T$: $C_{a,j} = wT + R$, $R_j = B_j = T + \tau$ (one
read node per block; no two read nodes ever address the same block, since their bases differ by multiples of 3 and
offsets are $< 3$). Every wire of every read node is sent, so $U_j = wT + R$ (positions $\ge R$ of block $3T$ are not
stored).

### 1B.4 Theorem 2: reconstruction (two-level one-hot selection)

Inputs: index wires, $\mathit{use}$, the selector wires, answers $A_1 = (A_1[m][c])_{m<T, c<w} \| (A_1^t[p])_{p<R}$
and $A_2$ likewise. Procedure (`build_client_A`, after the query part):

1. **Low one-hot** $h = $ `build_onehot`$(i_0, \dots, i_{\beta-1})$: $2^\beta$ literals with $h[c] = [i \bmod w = c]$.
   For $b = 1$ the two literals are $\neg i_0, i_0$ (no gate). For $b \ge 2$: decode the low $\lfloor b/2\rfloor$ bits
   and the high $\lceil b/2\rceil$ bits recursively and output $h[v] = h_{lo}[v \bmod 2^{\lfloor b/2\rfloor}] \wedge
   h_{hi}[v \gg \lfloor b/2\rfloor]$, one gate per output with negated literals absorbed into the gate's table.
   Gates: exactly $\mathrm{Dec}(\beta)$ (each output gate has a distinct input pair, so nothing merges).
2. **Rows.** For each $m < T$: $s_1[m] = \bigoplus_{c<w} (h[c] \wedge A_1[m][c])$ and
   $s_2[m] = \bigoplus_{c<w} (h[c] \wedge A_2[m][c])$ (each $w$ ANDs and a chain of $w - 1$ XORs), then
   $t[m] = s_2[m] \oplus (\mathit{use} \wedge s_1[m])$. Gates: $T(2(2w - 1) + 2) = 4wT$.
3. **Tail** (iff $R \ge 1$): with $\theta = A_1^t \| A_2^t$ ($2R \le w$ bits; $\theta[p]$ is meant to be
   $x_{3wT + p}$), $t[T] = \bigoplus_{p < 2R} (h[p] \wedge \theta[p])$: $2R + 2R - 1 = 4R - 1$ gates.
4. **High selection**: output $y = $ `build_mux_tree`$((t[0], \dots, t[J-1]), \mathit{sel})$, the reference
   multiplexer tree, verbatim: $3(J - 1)$ gates $= M(J, 1)$.

$G_R = \mathrm{Dec}(\beta) + 4wT + \tau(4R - 1) + 3(J - 1)$. No gate of steps 1–4 can merge with another or with
a query gate: each has at least one input wire (an answer wire, a decoder literal pair or a chain wire) used by no
other gate of the same table. The small-case test compares the closed form with the built circuit's gate count for
210 parameter sets (all branches: $\beta = 1..5$, $T \in \{1,2,3,5,8\}$, $R \in \{0, 1, w/2\}$, $k \in \{2,4,6\}$).

#### 1B.4.1 Correctness of Theorem 2 (perfect)

Fix $x$, $i < n_0$ and the coins. *Tail index* ($i \ge 3wT$): $p = i - 3wT < 2R \le w$ and, since $w \mid 3wT$,
$i \bmod w = p$; $\lfloor i/3w\rfloor = T$, so the multiplexer returns $t[T] = \theta[p]$, which is
$x[3wT + p]$ by §1B.1 and §1B.3 (server 1 sends tail positions $[0,R)$, server 2 sends $[R, 2R)$ of the tail).
*Row index*: $i = 3wm + aw + c$ with $m < T$, $a \in \{0,1,2\}$, $c < w$. The multiplexer selects $t[m]$ and
$h$ selects column $c$, so $y = A_2[m][c] \oplus (\mathit{use} \wedge A_1[m][c])$. Server 2 sent
$X_{3m + q_2}$ and server 1 sent $P_{m, q_1}$ with $q_2 = a + r$, $q_1 = a - r$ (mod 3).
If $r = 0$: $\mathit{use} = 0$, $q_2 = a$, and $y = X_{3m+a}[c] = x_i$.
If $r \ne 0$: $\mathit{use} = 1$ and $P_{m, a - r} = X_{3m + (a - r + 1)} \oplus X_{3m + (a - r + 2)}$ (parts mod 3).
For $r = 1$ this is $X_{3m+a} \oplus X_{3m+a+1}$; for $r = 2$ it is $X_{3m+a-1} \oplus X_{3m+a} = X_{3m+a+2}
\oplus X_{3m+a}$. In both cases $P_{m,a-r} = X_{3m+a} \oplus X_{3m+(a+r)}$, so
$y = X_{3m+a+r}[c] \oplus X_{3m+a}[c] \oplus X_{3m+a+r}[c] = x_i$. Hence $\varepsilon_c = 0$.

#### 1B.4.2 Privacy of Theorem 2 ($\varepsilon_p = 2^{-k}$ exactly)

The integer $Z = \sum_u z_u 2^u$ is uniform on $[0, 2^k)$. With $k$ even, $2^k \equiv 1 \pmod 3$; write
$Q = (2^k - 1)/3$. Then $\Pr[r = 0] = (Q+1)/2^k$ and $\Pr[r = 1] = \Pr[r = 2] = Q/2^k$. Server 1's view is
determined by $q_1 = (a - r) \bmod 3$ (rules §7: its structure and coins do not depend on $i$), and server 2's by
$q_2 = (a + r) \bmod 3$. For index $i$ with part $a$, $q_j$ has the distribution of $r$ shifted by $\pm a$: it puts
mass $(Q+1)/2^k$ on $a$ and $Q/2^k$ on each other trit. For two indices with parts $a \ne a'$ the statistical
distance is $\tfrac12(1/2^k + 1/2^k) = 2^{-k}$, and it is 0 when $a = a'$. The row, column and tail position are not
sent. Hence $\varepsilon_p = 2^{-k}$ exactly for each server; the declaration is `kp = k` ($k \ge 128$). The test
`small_case_test` part (d) checks the distribution of $r$ exactly for $k = 2, \dots, 10$ through the same builder.

### 1B.5 Theorem 2: no padding (rules §5) and small-case tests

1. *Stored bits.* Every stored bit is read on some execution (server $j$ reads one block of every row, and over
   executions $q_j$ takes every value, so every block $3m + v$ is read; block $3T$ is read by a constant read). Every
   read wire is sent and feeds an AND gate with a decoder literal, so it is used. Block $3T$ stores exactly $R$ bits.
2. *Message bits.* Each answer bit determines the output on some execution (the one whose index selects it, with
   $r \ne 0$ for server-1 row bits); no answer bit equals another bit of the same message on every execution. The two
   query bits are not equal on every execution and both matter.
3. *Removable gates.* Every one-hot output $h[c]$ is used (each row has an AND for every $c < w$, $T \ge 1$). Replacing
   any selection AND by a constant, its input or its negation changes the output when $i$ selects that position (for
   a suitable database); every chain XOR merges disjoint, individually observable sets of terms; $\mathit{use}$ and the
   $t[m]$ gates are needed by §1B.4.1; the coin tree and `add3` gates are needed for exact $q_j$ values.
   `divmod_constant` and `build_mux_tree` are the reference circuits $D$ and $M$, verbatim (charged at exactly
   $D(n_0, 3w)$ and $M(J, 1)$). `tri_small_case_test()` runs the exact single-gate output-level ODC scan of rules §5
   (replacement by $0, 1, a, \neg a, b, \neg b$, plus absorbable-NOT detection) over all client outputs (both queries
   and the reconstructed bit) and **all** valid executions (every database, index and coin string) of 8 small cases,
   and finds nothing; only the reference divider is exempt (the multiplexer trees are scanned and clean). On the same
   executions `wire_identity_scan` checks the reviewer standard: no counted gate equals a constant or any existing
   non-descendant wire (or its negation); it finds nothing. All $D(n_0, 3w)$ divider gates feed a used output (the
   divider's remainder bits are the part wires, and every carry, comparison and remainder gate feeds the final
   remainder), and no other query gate has a constant input.
4. *Duplicate reads.* None: the read bases of the rows differ by multiples of 3 and offsets are $< 3$.
5. *Error-only subcircuits.* None: the only randomness is $r$, which makes the queries private.

**Small-case tests (rules §8 item 5).** Theorem 2 is stated for $w = 32768$; the builders take $\beta$ ($w = 2^\beta$)
as a parameter so the tests run the identical code at $\beta \le 5$, outside the theorem's range (allowed by rules
§8 item 5). `tri_small_case_test()` uses the same builders (`build_query_A`,
`build_client_A`, `build_onehot`, `build_coin_trit`, `add3`, and the verbatim reference `divmod_constant` and
`build_mux_tree`) that define the counts: (a) it compares $G_Q$, $G_R$ of Theorem 2 with the built circuits for 210
parameter sets ($\beta = 1..5$, $T \in \{1,2,3,5,8\}$, $R \in \{0, 1, w/2\}$, $k \in \{2,4,6\}$) and the built
divider with `D_ref`, and builds the listed points' query circuits at full size; (b) for
$(T, R, k, \beta) \in \{(1,0,2,1), (1,1,2,1), (2,0,2,1), (2,1,2,1), (1,1,4,1), (1,0,6,1), (1,1,2,2), (1,2,2,2)\}$ it
evaluates the built client circuit on every database $x \in \{0,1\}^{n_0}$, every index and every coin string, with
the answers computed directly from the stored structures of §1B.1, and checks the query wires against
$(a \mp r) \bmod 3$ and the output against $x_i$; (c) runs the ODC scan above; (d) checks the exact distribution of
$r$ for $k = 2..10$. The cases cover every branch used at the listed points (decoder base case and recursion, $R = 0$
and $R \ge 1$, multiplexer trees with $J = 1$, even and odd $J$, coin trees with one, two and three leaves, the divider
on restricted ranges).

## 5. Exact evaluation of the nominated direct sums at `n = 10^{10}` (rules §5.3)

**`7 × m17D9 + 1 × triKP_T45002_R0_k128`.** Native data: `X` per server `['2147483648', '3214', '3214', '105316352', '32', '12158042112', '17', '105316352']` (`[S, R, B, U, G_A, G_P, C_q, C_a]`,
both servers equal), `G_Q,X = 1136`, `G_R,X = 421,360,535`; `Y` server 1 `['4423876608', '45002', '45002', '1474625536', '0', '4423876608', '2', '1474625536']`, server 2 `['4423876608', '45002', '45002', '1474625536', '0', '0', '2', '1474625536']`,
`G_Q,Y = 602`, `G_R,Y = 5,898,670,383`. `S_X` is a multiple of `w`, so the `a` copies of `X` have no alignment gap, and the single copy of `Y` is last, so it occupies exactly `S_Y` bits (rules §5.3: `S = a·⌈S_X⌉_w + (b − 1)·⌈S_Y⌉_w + S_Y`).
- Per server: `S = 7·2,147,483,648 + 4,423,876,608 = 19,456,262,144`; `R = 7·3214 + 45002 = 67500`;
  `G_A = 7·32 + 0 = 224`; `W = 32768·67500 + 224 = 2,211,840,224`.
- `C = (17 + 2) + 7·105,316,352 + 1,474,625,536 = 2,211,840,019`.
- `P = S_1 + G_P,1 = 19,456,262,144 + 7·12,158,042,112 + 4,423,876,608 = 108,986,433,536` (server 1 has the larger `G_P`).
- `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, 7) + Sel(Y, 1) + 3`
  `= 1136 + 602 + 203 + 35 + 98 + 2,949,523,763 + 5,898,670,383 + 3 = 8,848,196,223`, with
  `Sel(X, 7) = min(G_R,X + 2·M(7, C_a,X), 7·G_R,X + M(7, 1)) = 2,949,523,763` and `Sel(Y, 1) = G_R,Y` (one copy: `M(1, ·) = 0`).

**`12 × m13D7 + 1 × triKP_T94862_R0_k128`.** Native data: `X` per server `['134217728', '378', '378', '12386304', '24', '545914880', '13', '12386304']` (`[S, R, B, U, G_A, G_P, C_q, C_a]`,
both servers equal), `G_Q,X = 500`, `G_R,X = 49,614,363`; `Y` server 1 `['9325314048', '94862', '94862', '3108438016', '0', '9325314048', '2', '3108438016']`, server 2 `['9325314048', '94862', '94862', '3108438016', '0', '0', '2', '3108438016']`,
`G_Q,Y = 607`, `G_R,Y = 12,434,069,883`. `S_X` is a multiple of `w`, so the `a` copies of `X` have no alignment gap, and the single copy of `Y` is last, so it occupies exactly `S_Y` bits (rules §5.3: `S = a·⌈S_X⌉_w + (b − 1)·⌈S_Y⌉_w + S_Y`).
- Per server: `S = 12·134,217,728 + 9,325,314,048 = 10,935,926,784`; `R = 12·378 + 94862 = 99398`;
  `G_A = 12·24 + 0 = 288`; `W = 32768·99398 + 288 = 3,257,073,952`.
- `C = (13 + 2) + 12·12,386,304 + 3,108,438,016 = 3,257,073,679`.
- `P = S_1 + G_P,1 = 10,935,926,784 + 12·545,914,880 + 9,325,314,048 = 26,812,219,392` (server 1 has the larger `G_P`).
- `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, 12) + Sel(Y, 1) + 3`
  `= 500 + 607 + 231 + 29 + 51 + 595,372,389 + 12,434,069,883 + 3 = 13,029,443,693`, with
  `Sel(X, 12) = min(G_R,X + 2·M(12, C_a,X), 12·G_R,X + M(12, 1)) = 595,372,389` and `Sel(Y, 1) = G_R,Y` (one copy: `M(1, ·) = 0`).

## 6. Native points & nominations

`costs.py` declares `m9D5`, `m13D7`, `m17D9`, `m21D11`, `triKP_T45002_R0_k128`, `triKP_T94862_R0_k128` and nominates `7 × m17D9 + 1 × triKP_T45002_R0_k128`, `12 × m13D7 + 1 × triKP_T94862_R0_k128` at `n = 10^{10}`. `small_case_test()` runs the Theorem 1 tests of
the base submission unchanged and `tri_small_case_test()` (§1B.5) for Theorem 2.

## 7. Relation to published work; what is new

- Theorem 1 is the `fd-halfspace-4KiB` finite-difference scheme (Henzinger–Ragavan style odd-degree finite differences with
  half-space storage) from the earlier submission on this track; it is reproduced verbatim with its code.
- Theorem 2 is the $K_3$ triangle pair-XOR two-server scheme (as in the earlier tri-xor submission), proved here as one
  native point of arbitrary size $n_0 = 3wT + 2R$ with a Klein–Paterson-style two-level selection: one shared one-hot
  decoder of the in-block offset serves every row of both answers ($G_R pprox 4n_0/3$ instead of $5n_0/3$), and the
  query uses a 6-gate mod-3 adder ($G_Q = D(n_0, 3w) + 4k + 7$).
- **New here:** the direct sums use one copy of a Theorem 2 point, so the rules' selection charge `Sel(Y, b)` is just
  `G_R,Y`; at equal (or lower) W, S, C, P this lowers L by 14–20% against the
  earlier direct-sum points listed in the corollaries.
