# Minimum-Communication Cyclic-Orbit `K_{6k+4}^{(3)}` Woodruff–Yekhanin Two-Server PIR (`wy-k3-cyclic-6kp4`) at `n = 10^{10}`

> Written against `rules.md` revision 6.4, sections 2 to 8. For every integer pair `(p, k)` with `p ≥ 4` and
> `2^{p − 1} ≤ k ≤ ⌊(2^{p + 1} − 3) / 3⌋`, setting `B = 6k + 4` yields `gcd(B, 3) = 1` so `Z_B` acts freely on all
> `H = C(B, 3) = B · (3k + 1) · (2k + 1)` 3-subsets of `Z_B`, decomposing them into an exact `(3k + 1) × (2k + 1)`
> orbit rectangle with zero holes and a closed-form 3-case bijection realized by a zero-NOT, zero-ODC index-only
> unranking circuit. Every cost below is exact for the circuits constructed in `costs.py`.

Notation. `w = 32,768 = 2^{15}` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` outside `0 ≤ b ≤ a`).
`[N] = {0, …, N − 1}`. All bit arithmetic is over `F_2`: `⊕` is XOR, `∧` is AND, `∨` is OR.

---

## 0. The theorem

**Theorem (`wy-k3-cyclic-6kp4`).** Let `p ≥ 4` and `k` be integers satisfying

    2^{p − 1} ≤ k ≤ ⌊(2^{p + 1} − 3) / 3⌋,

and put `B = 6k + 4`, `h = 3k + 2`, `hm1 = h − 1 = 3k + 1`, `q = 2k + 1`, `n_0 = C(B, 3) = B · hm1 · q`, and
`R_0 = ⌈n_0 / w⌉` (`w = 32,768`, block size `L_blk = 1` bit per 3-subset). Then there is a two-server
information-theoretic PIR scheme (`wy-k3-cyclic-6kp4`) for databases of `n_0` bits, with perfect correctness
(`ε_c = 0`, `kc = p`) and perfect one-server privacy (`ε_p = 0`, `kp = p`), whose circuits have, for each server
`j ∈ {1, 2}`:

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `n_0 = C(B, 3)` |
| `R_j` (read nodes) | `R_0 = ⌈n_0 / w⌉` |
| `B_j` (distinct blocks read) | `R_0 = ⌈n_0 / w⌉` |
| `U_j` (distinct stored bits used) | `n_0` |
| `G_A,j` (answer gates) | `4 · n_0 + 4 · C(B − 1, 2) − B` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j`, `C_a,j` (message lengths) | `B`, `B` |

and, for the client:

    G_Q = GQ_unrank_6kp4(p, k) + B,
    G_R = 3 · B − 1,

where `GQ_unrank_6kp4(p, k)` is the procedure-defined exact reachable gate count of the zero-NOT index-only unranking
circuit `build_unrank_6kp4(p, k)` (`i ∈ [n_0) ↦ oh ∈ {0, 1}^B`, zero coin inputs) in §3.2 and `costs.py`, and `+ B`
is the closed-form count of the disjoint one-time-pad coin-masking XOR layer `q_2[j] = u[j] ⊕ oh[j]`.

Hence the scored costs of a native point are:

    W = w · ⌈n_0 / w⌉ + 4 · n_0 + 4 · C(B − 1, 2) − B,
    S = n_0,
    C = 2 · B,
    L = GQ_unrank_6kp4(p, k) + 4 · B − 1,
    P = n_0,

with `ε_c = ε_p = 0` (`perfect`).

**Corollary (Headline point `k652_B3916` at `n = 10^{10}`, `pad`).** Instantiating `p = 10`, `k = 652`
(`512 ≤ 652 ≤ 681 = ⌊(2^{11} − 3)/3⌋`) gives `B = 6 · 652 + 4 = 3,916`, `h = 1,958`, `hm1 = 1,957`, `q = 1,305`,
`n_0 = C(3,916, 3) = 3,916 · 1,957 · 1,305 = 10,001,013,660 ≥ 10^{10}`, `R_0 = ⌈n_0 / 32,768⌉ = 305,207`,
`G_A,j = 4 · 10,001,013,660 + 4 · C(3,915, 2) − 3,916 = 40,034,697,344`, `GQ_unrank_6kp4(10, 652) = 21,562`,
`G_Q = 21,562 + 3,916 = 25,478`, and `G_R = 3 · 3,916 − 1 = 11,747`. Satisfying `5 · 10^9 ≤ S ≤ 10^{14}`, padding
to `n = 10^{10}` (`rules.md` §5.3) achieves exact scored costs:

    W = 50,035,720,320,
    S = 10,001,013,660,
    C = 7,832,
    L = 37,225   (G_Q = 21,562 + 3,916 = 25,478, G_R = 11,747),
    P = 10,001,013,660.

---

## 1. Exact 3-case zero-hole cyclic-orbit bijection on `Z_{6k+4}`

### 1.1 Free `Z_B`-action and canonical gap set

Because `B = 6k + 4 ≡ 1 (mod 3)`, we have `gcd(B, 3) = 1`. Every 3-subset `T = {u, v, w} ⊂ Z_B` has three positive
cyclic gaps `(g_1, g_2, g_3)` summing to `B`. Because `3 ∤ B`, no 3-subset can satisfy `g_1 = g_2 = g_3`, so the
cyclic translation action `(a, T) ↦ T + a (mod B)` of `Z_B` is **strictly free** on all `C(B, 3)` 3-subsets of `Z_B`.
Every orbit has size exactly `B`, and the number of orbits is

    M(B) = C(B, 3) / B = (B − 1)(B − 2) / 6 = (6k + 3)(6k + 2) / 6 = (2k + 1)(3k + 1) = q · hm1.

Every orbit contains a unique canonical gap triple `(d_1, d_2, d_3)` (`d_1, d_2, d_3 ≥ 1`, `d_1 + d_2 + d_3 = B`)
defined explicitly by the 3-case closed-form map `φ : [hm1] × [q] → Z_{>0}^2` below:
- **Case 1 (Left piece, `y ∈ [0, q)`, `x ∈ [0, hm1)` with `x + ⌊y/2⌋ < hm1`):**
  `d_1 = y + 1 ∈ [1, 2k + 1]`, `d_2 = x + 1 ∈ [1, hm1 − ⌊y/2⌋]`, `d_3 = B − d_1 − d_2`.
- **Case 2 (Right piece, even `y = 2r`, `r ∈ [1, k]`, with `x + r ≥ hm1`, i.e., `hm1 − r ≤ x ≤ hm1 − 1`):**
  `d_1 = h − r ∈ [2k + 2, 3k + 1]`, `d_2 = hm1 − x ∈ [1, r]`, `d_3 = B − d_1 − d_2 = 1 + r + x ≥ 3k + 2`.
- **Case 3 (Right piece, odd `y = 2r + 1`, `r ∈ [1, k − 1]`, with `x + r ≥ hm1`, i.e., `hm1 − r ≤ x ≤ hm1 − 1`):**
  `d_1 = h − 1 − r = 3k + 1 − r ∈ [2k + 2, 3k]`, `d_2 = (r + 1) + (hm1 − x) ∈ [r + 2, 2r + 1]`, `d_3 = B − d_1 − d_2`.
  (Note that for `r = 0`, `x + 0 < hm1` holds for all `x ∈ [0, hm1)`, so Case 3 occurs only for `1 ≤ r ≤ k − 1`.)

Let us prove rigorously that `ref_core_6kp4 : [hm1] × [q] → {(d_1, d_2)}` induces a **bijection** from
`[B] × [hm1] × [q]` onto all `C(B, 3)` unordered 3-subsets of `Z_B`!

**Lemma 1 (Exact zero-hole orbit bijection for `B = 6k + 4`).** For every integer `k ≥ 1` (`B = 6k + 4`, `h = 3k + 2`,
`hm1 = 3k + 1`, `q = 2k + 1`), define `φ(x, y) = (d_1, d_2)` on `[hm1] × [q]` with `y_hi = ⌊y / 2⌋`, `par = y mod 2`:
1. If `x + y_hi < hm1`: `(d_1, d_2) = (y + 1, x + 1)`.
2. If `x + y_hi ≥ hm1` and `par = 0`: `(d_1, d_2) = (h − y_hi, hm1 − x)`.
3. If `x + y_hi ≥ hm1` and `par = 1`: `(d_1, d_2) = (h − 1 − y_hi, y_hi + 1 + hm1 − x)`.

Then the map `(a, x, y) ↦ {a, (a + d_1) mod B, (a + d_1 + d_2) mod B}` is a bijection from `[B] × [hm1] × [q]` onto
the set of all `C(B, 3)` unordered 3-subsets of `Z_B`.

*Proof.* First verify every `(d_1, d_2)` produced by `φ` has `d_1, d_2 ≥ 1` and `d_1 + d_2 < B`, so `d_3 = B − d_1 − d_2 ≥ 1`
and `{a, a + d_1, a + d_1 + d_2}` is a valid 3-subset of `Z_B`:
- In Case 1: `1 ≤ d_1 ≤ 2k + 1`, `1 ≤ d_2 ≤ 3k + 1 − y_hi`, so `d_1 + d_2 ≤ (2 y_hi + 2) + (3k + 1 − y_hi) = 3k + 3 + y_hi ≤ 4k + 3 < 6k + 4 = B`.
- In Case 2 (`y = 2r`, `1 ≤ r ≤ k`, `hm1 − r ≤ x ≤ hm1 − 1`): `d_1 = 3k + 2 − r ∈ [2k + 2, 3k + 1]`,
  `d_2 = hm1 − x ∈ [1, r]`, so `d_1 + d_2 ≤ 3k + 2 < B` and `d_3 = B − d_1 − d_2 ≥ 3k + 2`.
- In Case 3 (`y = 2r + 1`, `1 ≤ r ≤ k − 1`, `hm1 − r ≤ x ≤ hm1 − 1`): `d_1 = 3k + 1 − r ∈ [2k + 2, 3k]`,
  `d_2 = r + 1 + (hm1 − x) ∈ [r + 2, 2r + 1]`, so `d_1 + d_2 = 3k + 2 + (hm1 − x) ∈ [3k + 3, 3k + 2 + r] ⊆ [3k + 3, 4k + 1] < B`
  and `d_3 = B − d_1 − d_2 = 3k + 2 − (hm1 − x) ∈ [2k + 3, 3k + 1]`.

Next, identify each cyclic orbit of 3-subsets with its unique cyclic equivalence class of positive gap triples
`[(g_1, g_2, g_3)]` summing to `B = 6k + 4` (under cyclic shifts `(g_1, g_2, g_3) ∼ (g_2, g_3, g_1) ∼ (g_3, g_1, g_2)`).
Since the domain `[B] × [hm1] × [q]` and codomain `C(B, 3)` have equal finite cardinality `B · hm1 · q`, it suffices
to show that the `hm1 · q` triples `(d_1, d_2, d_3)` produced by `φ` lie in **pairwise distinct cyclic classes**!
Partition the image of `φ` into two disjoint ranges of `d_1`:
- **Set `A` (`1 ≤ d_1 ≤ 2k + 1`, Case 1):** `d_1 = y + 1 ∈ [1, 2k + 1]`, `d_2 ∈ [1, 3k + 1 − ⌊y/2⌋]`,
  `d_3 = B − d_1 − d_2`. Notice the minimum gap in `A` is `≤ 2k + 1`:
  - Specifically, compute `d_3 − d_1 = B − 2 d_1 − d_2`. For `d_1 = 2r + 1` (`y = 2r, 0 ≤ r ≤ k`):
    `d_2 ≤ 3k + 1 − r`, so `d_3 = 6k + 4 − (2r + 1) − d_2 ≥ 3k + 2 − r ≥ 2k + 2 > d_1` ALWAYS!
  - For `d_1 = 2r + 2` (`y = 2r + 1, 0 ≤ r ≤ k − 1`): `d_2 ≤ 3k + 1 − r`, so
    `d_3 = 6k + 4 − (2r + 2) − d_2 ≥ 3k + 1 − r ≥ 2k + 2 > d_1` ALWAYS!
  - Hence for **every** triple in Set `A`, `d_3 ≥ 2k + 2 > 2k + 1 ≥ d_1`.
  - Suppose two triples `(d_1, d_2, d_3)` and `(d_1', d_2', d_3')` in `A` were non-trivial cyclic shifts of each other:
    - If `(d_1', d_2', d_3') = (d_2, d_3, d_1)`, then `d_3' = d_1 ≤ 2k + 1`, contradicting `d_3' ≥ 2k + 2`.
    - If `(d_1', d_2', d_3') = (d_3, d_1, d_2)`, then `d_1' = d_3 ≥ 2k + 2`, contradicting `d_1' ≤ 2k + 1`.
    - Therefore no two distinct triples in Set `A` lie in the same cyclic class.
- **Set `B_set` (`2k + 2 ≤ d_1 ≤ 3k + 1`, Cases 2 & 3):**
  Let us rewrite `d_1 = 3k + 2 − s` with `s ∈ [1, k]` (`s = r` in Case 2; `s = r + 1` in Case 3, where `1 ≤ r ≤ k − 1 ⇔ 2 ≤ s ≤ k`!):
  - From Case 2 (`s = r ∈ [1, k]`): `d_1 = 3k + 2 − s`, `d_2 ∈ [1, s]`, `d_3 = 3k + 2 + s − d_2 ∈ [3k + 2, 3k + 1 + s]`.
  - From Case 3 (`s = r + 1 ∈ [2, k]`): `d_1 = 3k + 2 − s`, `d_2 = s + (hm1 − x) ∈ [s + 1, 2s − 1]`,
    `d_3 = 3k + 2 − (hm1 − x) = 3k + 2 + s − d_2 ∈ [3k + 3 − s, 3k + 1]`.
  - Combining Cases 2 & 3 for each fixed `s ∈ [1, k]` (`d_1 = 3k + 2 − s ∈ [2k + 2, 3k + 1]`):
    `d_2` ranges **disjointly and bijectively** over `{1, …, 2s − 1}` (`2s − 1` values: `[1, s]` from Case 2 and `[s + 1, 2s − 1]` from Case 3 — note at `s = 1`, `2s − 1 = 1` comes solely from Case 2!).
  - Notice `d_2 ≤ 2s − 1 ≤ 2k − 1 < 2k + 2 ≤ d_1`, AND `d_3 = 3k + 2 + s − d_2 ≥ 3k + 2 + s − (2s − 1) = 3k + 3 − s = d_1 + 1 > d_1`!
  - Therefore **EVERY** triple in Set `B_set` satisfies the **STRICT inequality `d_2 < 2k + 2 ≤ d_1 < d_3`**!
  - Consequently:
    1. Because `d_2` is the UNIQUE minimum gap of `(d_1, d_2, d_3) ∈ B_set`, the cyclic shift putting the minimum gap
       first is `(d_2, d_3, d_1)` with first gap `d_2 ≤ 2k − 1`, second gap `d_3`, and third gap `d_1`.
    2. Can any two distinct triples in `B_set` be cyclic shifts of each other? NO — because in `B_set`, `d_2` is the
       unique smallest gap and `d_1` is the unique middle gap (`d_2 < d_1 < d_3`), so a triple in `B_set` is uniquely
       recovered from its cyclic class!
    3. Can a triple `(d_1, d_2, d_3) ∈ B_set` be a cyclic shift of a triple `(a_1, a_2, a_3) ∈ A`?
       Suppose `(a_1, a_2, a_3) ∈ A` is a cyclic shift of `(d_1, d_2, d_3) ∈ B_set`. Since `a_1 ≤ 2k + 1` while
       `d_1, d_3 ≥ 2k + 2` and `d_2 ≤ 2k − 1`, the only possible shift is `(a_1, a_2, a_3) = (d_2, d_3, d_1)`.
       Putting `a_1 = d_2 ∈ [1, 2s − 1]`, we have `d_3 = 3k + 2 + s − a_1`, whereas every triple in Set `A` with first
       gap `a_1` satisfies `a_2 ≤ 3k + 1 − ⌊(a_1 − 1)/2⌋`. Comparing the two bounds:
       `d_3 − (3k + 1 − ⌊(a_1 − 1)/2⌋) = 1 + s − a_1 + ⌊(a_1 − 1)/2⌋ = 1 + s − ⌈(a_1 + 1)/2⌉`.
       Since `a_1 = d_2 ≤ 2s − 1`, we have `⌈(a_1 + 1)/2⌉ ≤ ⌈2s / 2⌉ = s`, hence
       `d_3 − (3k + 1 − ⌊(a_1 − 1)/2⌋) ≥ 1 > 0`.
       Thus `d_3 > 3k + 1 − ⌊(a_1 − 1)/2⌋` always, so `(d_2, d_3, d_1) ∉ A`.

Hence all `hm1 · q` triples produced by `φ` lie in pairwise distinct cyclic classes, proving Lemma 1 for **every** `k ≥ 1`. ∎

### 1.2 Polynomial encoding and storage layout (`G_P = 0`)

Identify the `n_0 = C(B, 3)` database bits `x ∈ {0, 1}^{n_0}` with the coefficients of the homogeneous degree-3
multilinear polynomial over `F_2`:

    F(q) = ⊕_{0 ≤ b_1 < b_2 < b_3 < B} x[idx(b_1, b_2, b_3)] · q[b_1] · q[b_2] · q[b_3],    q ∈ {0, 1}^B,

where `idx(b_1, b_2, b_3) ∈ [n_0)` is the unique index whose cyclic bijection triple `{u, v, w}` equals `{b_1, b_2, b_3}`.
Both servers store the raw database `x` verbatim in `R_0 = ⌈n_0 / w⌉` 4 KiB blocks (last block truncated at bit `n_0`),
so `S_1 = S_2 = n_0`, `G_{P,1} = G_{P,2} = 0`, and during `Answer_j` each server reads all `R_0` blocks sequentially
(`R_j = B_j = R_0`, `U_j = n_0`, `0` addressing gates).

---

## 2. Protocol, correctness (`ε_c = 0`), and one-server privacy (`ε_p = 0`)

- **Preprocess (`Preprocess_1, Preprocess_2`):** Identity (`0` gates, `S_j = n_0`).
- **Query (`Query(i; u)`):** Given `i ∈ [n_0)` and uniform `u ∈ {0, 1}^B`, run the index-only unranking circuit
  `build_unrank_6kp4(p, k)` on `i` to produce the weight-3 indicator `oh ∈ {0, 1}^B` with `oh[u_v] = oh[v_v] = oh[w_v] = 1`
  at the unique triple `{u_v, v_v, w_v}` mapped to `i`, then mask `q_2[j] = u[j] ⊕ oh[j]` for `j ∈ [B]`. Send `q_1 = u`
  to Server 1 (free wiring), `q_2` to Server 2 (`C_{q,1} = C_{q,2} = B`), and keep `oh`.
- **Answer (`Answer_j(q_j)`):** Server `j` reads all `R_0` blocks (`U_j = n_0`) and computes the `B`-bit partial
  derivative vector `a_j = ∇F(q_j) ∈ {0, 1}^B`:
      `a_j[blk] = ∂F / ∂q[blk] (q_j) = ⊕_{b_1 < b_2, b_1, b_2 ≠ blk} x[idx({blk, b_1, b_2})] · q_j[b_1] · q_j[b_2]`,
  using the 3-stage factored circuit `build_answer_6kp4(k)` (§3.3). Sends `a_j` (`C_{a,1} = C_{a,2} = B`).
- **Reconstruct (`Reconstruct(oh, a_1, a_2)`):** Output `⊕_{blk = 0}^{B − 1} (oh[blk] ∧ (a_1[blk] ⊕ a_2[blk]))`.

**Correctness (`ε_c = 0`):** Let `Q = {u_v, v_v, w_v}` be the support of `oh` (`|Q| = 3`). Then
`Reconstruct` computes `⊕_{blk ∈ Q} (∂F/∂q[blk](u) ⊕ ∂F/∂q[blk](u ⊕ 1_Q))`. By linearity over `F_2`, consider any
monomial `M_T(q) = q[b_1] q[b_2] q[b_3]` with `T = {b_1, b_2, b_3}`:
- If `|T ∩ Q| = 0`: every `blk ∈ Q` has `∂M_T / ∂q[blk] = 0`, contributing `0`.
- If `|T ∩ Q| = 1`, say `T ∩ Q = {b_1}`: `∂M_T / ∂q[b_1] = q[b_2] q[b_3]` depends on neither variable in `Q`, so
  evaluating at `u` and `u ⊕ 1_Q` gives identical values whose XOR is `0`.
- If `|T ∩ Q| = 2`, say `T ∩ Q = {b_1, b_2}` and `b_3 ∉ Q`: `∂M_T/∂q[b_1](u) ⊕ ∂M_T/∂q[b_1](u ⊕ 1_Q) = u[b_3]`,
  and `∂M_T/∂q[b_2](u) ⊕ ∂M_T/∂q[b_2](u ⊕ 1_Q) = u[b_3]`; their XOR is `u[b_3] ⊕ u[b_3] = 0`.
- If `T = Q`: each of the three derivatives contributes `(u[a] u[b]) ⊕ ((u[a] ⊕ 1)(u[b] ⊕ 1)) = u[a] ⊕ u[b] ⊕ 1`.
  Summing all three pairs over `F_2` gives `(u[v] ⊕ u[w] ⊕ 1) ⊕ (u[u] ⊕ u[w] ⊕ 1) ⊕ (u[u] ⊕ u[v] ⊕ 1) = 1`!
Hence `Reconstruct` outputs `x[i]` with probability `1` for every `x ∈ {0, 1}^{n_0}` and every `i ∈ [n_0)`.

**Privacy (`ε_p = 0`):** `q_1 = u` and `q_2 = u ⊕ oh` are each marginally uniform on `{0, 1}^B` for every `i ∈ [n_0)`.

---

## 3. Exact gate counts and §5 kind-3 irredundancy

All circuits use only 2-input `B_2` gates with **zero standalone NOT gates**.

### 3.1 Preprocessing: `G_{P,j} = 0`

Both servers store `x` verbatim (`0` gates).

### 3.2 Query: `G_Q = GQ_unrank_6kp4(p, k) + B` (zero NOTs, zero ODCs)

`Query(i; u)` decomposes into two strictly disjoint stages:
1. The **index-only unranking circuit** `build_unrank_6kp4(p, k)` (`i ∈ [n_0) ↦ oh ∈ {0, 1}^B`, zero coin inputs),
   whose exact reachable gate count `GQ_unrank_6kp4(p, k)` is the submission's sole procedure-defined count (§8.5;
   `21,562` gates at `p = 10, k = 652`).
2. The **one-time-pad coin-masking layer** `q_2[blk] = u[blk] ⊕ oh[blk]` (`blk ∈ [B]`). Because each `u[blk]` is an
   independent fresh coin input wire not entering `build_unrank_6kp4` and every output wire `oh[blk]` is non-constant
   over `i ∈ [n_0)` (equal to `1` on exactly `C(B − 1, 2) > 0` indices and `0` on `C(B − 1, 3) > 0` indices), none
   of these `B` XOR gates can fold or merge with any gate of `build_unrank_6kp4` or with one another. Hence the
   masking layer contributes **exactly `B`** irredundant 2-input gates (`3,916` at `k = 652`), proving
   `G_Q = GQ_unrank_6kp4(p, k) + B` (`21,562 + 3,916 = 25,478`) identically over the entire parameter range.

`build_unrank_6kp4(p, k)` in `costs.py` cascades four signed-literal, zero-NOT sub-modules:

#### 3.2a Canonical MSB-first constant-divisor division (`build_divmod_const_clean`)

We extract `(i_1, a) = divmod(i, B)` (with `max_x = H − 1`) and `(y, x) = divmod(i_1, hm1)` (with `max_x = hm1 · q − 1`),
leaving `y ∈ [0, q)` directly as the quotient with zero third division.

**Pseudocode for `build_divmod_const_clean(c, x_lits, D, max_x)` (`D ≥ 2, 0 ≤ X ≤ max_x`):**
1. Write `D = 2^s · d_odd` with `d_odd` odd. Split `x_lits` into LSB slice `lo = x_lits[:s]` (`0` gates) and MSB slice
   `hi = x_lits[s:]` (`max_hi = max_x >> s`). If `d_odd = 1`, return `(hi, lo)`.
2. Let `w_d = bit_length(d_odd − 1)`. Initialize `rem = []`, `hi_rem = 0`, `q_msb = []`.
3. For `j = len(hi) − 1` down to `0`:
   - Set `cand = [hi[j]] + rem`, `hi_cand = min(2 · hi_rem + 1, max_hi >> j)`, `w_c = bit_length(hi_cand)`, truncate
     `cand = cand[:w_c]`.
   - If `hi_cand < d_odd`: set `rem ← cand`, `hi_rem ← hi_cand` (`q_j = 0` identically, `0` gates) and continue.
   - Otherwise (`d_odd ≤ hi_cand ≤ 2 d_odd − 1`): let `neg_d = 2^{w_c} − d_odd`. Compute the carry chain `carries[0..w_c−1]`
     and carry-out `q_j` of `cand + neg_d` (`carry = ZERO_L`; for `b = 0..w_c−1`, record `carries[b] = carry` and
     update `carry ← cand[b] ∨ carry` if `neg_d[b] = 1` else `cand[b] ∧ carry`). Append `q_j` to `q_msb`.
   - Set `max_sub = hi_cand − d_odd` and `w_out = min(w_d, w_c)`. For `b = 0..w_out−1`:
     - If `max_sub < 2^b`: `new_rem[b] = (¬q_j) ∧ cand[b]`.
     - Else: `diff = ¬carries[b]` if `neg_d[b] = 1` else `carries[b]`; `new_rem[b] = cand[b] ⊕ (q_j ∧ diff)`.
   - Set `rem ← new_rem`, `hi_rem ← d_odd − 1`.
4. Return `(reversed(q_msb), lo + rem)`.

**Whole-range inductive invariant (`0 ≤ X ≤ max_x`):** After processing `hi[n−1..j]`, `rem` is the exact canonical
binary encoding of `r_j = (X >> (s + j)) mod d_odd ∈ [0, d_odd − 1]` with `r_j ≤ hi_rem`, and `q_msb` holds the exact
prefix bits of `⌊(X >> s) / d_odd⌋`.
*Proof:* At step `j`, `cand` encodes `v = 2 r_{j+1} + hi[j] ≤ min(2 · hi_rem + 1, max_hi >> j) = hi_cand < 2^{w_c}`.
If `hi_cand < d_odd`, `v < d_odd` so `q_j = 0` and `r_j = v`. Otherwise `v + neg_d = v + 2^{w_c} − d_odd ≥ 2^{w_c}` iff
`v ≥ d_odd`, so the carry-out `q_j = [v ≥ d_odd]` is exact. Furthermore, `v − d_odd = (v + neg_d) mod 2^{w_c}`, whose
bit `b` equals `cand[b] ⊕ neg_d[b] ⊕ carries[b] = cand[b] ⊕ diff_b`; thus conditional subtraction `v − q_j · d_odd`
equals `cand[b] ⊕ (q_j ∧ diff_b)`. Whenever `max_sub = hi_cand − d_odd < 2^b`, `q_j = 1 ⇒ v − d_odd ≤ max_sub < 2^b`,
so bit `b` of `v − d_odd` is identically `0` and `new_rem[b] = (¬q_j) ∧ cand[b]` is exact. At `j = 0`, prepending
`lo = X mod 2^s` gives exact `(⌊X / D⌋, X mod D)` for every `D ≥ 2` and `0 ≤ X ≤ max_x`. ∎

#### 3.2b Zero-NOT, zero-ODC 3-case cyclic gap core (`build_core_6kp4`)

For every `(p, k)` with `p ≥ 4` and `2^{p − 1} ≤ k ≤ ⌊(2^{p + 1} − 3) / 3⌋`:
- Observe the exact bit-range inequalities:
  `2^{p − 1} ≤ k ⇒ 3k + 2 ≥ 3 · 2^{p − 1} + 2`, and `3k ≤ 2^{p + 1} − 3 ⇒ h = 3k + 2 ≤ 2^{p + 1} − 1 < 2^{p + 1}`,
  while `4k + 1 ≥ 2^{p + 1} + 1` and `B = 6k + 4 ∈ [3 · 2^p + 4, 2^{p + 2} − 2]`.
  In particular, putting `p_top = p + 1`:
  1. `((B >> p) & 3) = 3` (bits `p` and `p + 1` of `B − 1 = 6k + 3` are BOTH `1`, since `B − 1 ∈ [3 · 2^p + 3, 4 · 2^p − 3]`);
  2. `d_{12,r} = B − 1 − sub_t` ranges over `[2k + 3, 4k + 1]`, which straddles `2^{p + 1}` (`2k + 3 < 2^{p + 1} < 4k + 1`),
     so `bit_length(lo_d12r ⊕ hi_d12r) = p_top + 1 = p + 2`.

`build_core_6kp4(c, x_bits, y_bits, p, k)` computes `(d_1, d_{12})` from `x ∈ [0, hm1)` and `y = (y_hi, par) ∈ [0, q)`:
1. Compute `xpy = x + y_hi` (`w = bit_length(4k)` bits) via `_ladd_clean` and `ge_hm1 = [xpy ≥ hm1]` via `_lge_const`.
   Compute `y_p1 = y + 1` (`bit_length(2k + 1)` bits) via `_ladd_const`.
2. **Right-piece `d_1` (`ge_hm1 = 1`):** From Lemma 1, in Case 2 (`par = 0`) `d_1 = h − y_hi`, and in Case 3 (`par = 1`)
   `d_1 = h − 1 − y_hi`; both equal `h + (~y_hi) + (~par) (mod 2^w)` with `d_{1,r} ∈ [2k + 2, 3k + 1]`. Folding the
   constant MSB prefix above `w_d1r_var = bit_length((2k + 2) ⊕ (3k + 1))` computes `d_{1,r}` in one `_ladd_clean`
   with `cin = ~par`, and `d_1 = MUX(ge_hm1, y_p1, d_{1,r})`.
3. **Left-piece `d_{12}` (`ge_hm1 = 0`):** `d_{12,c1} = d_1 + d_2 = (y + 1) + (x + 1) = y_p1 + x + 1` via `_ladd_clean(..., cin = ONE_L)`.
4. **Right-piece `d_{12}` (`ge_hm1 = 1`):**
   - In Case 2 (`par = 0`): `d_1 + d_2 = (h − y_hi) + (hm1 − x) = (2h − 1) − (x + y_hi) = (B − 1) − xpy`, where
     `xpy ∈ [3k + 1, 4k]`.
   - In Case 3 (`par = 1`): `d_1 + d_2 = (h − 1 − y_hi) + (y_hi + 1 + hm1 − x) = (2h − 1) − x = (B − 1) − x`, where
     `x ≥ hm1 − (k − 1) = 2k + 2` and `x ≤ 3k`, so `x ∈ [2k + 2, 3k]`.
   - Unify both cases by selecting `sub_t = MUX(par, xpy, x)` across the `p_top = p + 1` bits (folding constant
     prefixes above `w_x0_var = bit_length((3k + 1) ⊕ (4k))` and `w_x1_var = bit_length((2k + 2) ⊕ (3k))`).
   - Subtract `d_{12,r} = (B − 1) − sub_t`: compute the low `p_top − 1 = p` bits `d12_r_lo` and carry-out `c_p`
     of `(B − 1) − sub_t` via `_lconst_sub(..., width = p, need_cout = True)`. Because bits `p` and `p + 1` of `B − 1`
     are both `1` (`((B >> p) & 3) = 3`):
     - At bit `p`: `d12_r` depends modulo `2^{p + 1}` only on bits `0 .. p` of `sub_t`, so
       `bit_p = 1 ⊕ (~sub_t[p]) ⊕ c_p = (~sub_t[p]) ⊕ (~c_p)` holds identically for both `par = 0` and `par = 1`.
     - At bit `p + 1`:
       - When `par = 0`: `sub_t = xpy ∈ [3k + 1, 4k]`, so `d_{12,r} = (B − 1) − xpy ≤ (6k + 3) − (3k + 1) = 3k + 2 < 2^{p + 1}`
         (since `3k ≤ 2^{p + 1} − 3`), hence bit `p + 1` of `d_{12,r}` is identically `0`.
       - When `par = 1`: `sub_t = x ∈ [2k + 2, 3k]`. Because `2^{p − 1} ≤ k ≤ ⌊(2^{p + 1} − 3)/3⌋`, we have
         `2^p < 2k + 2 ≤ x ≤ 3k < 2^{p + 1}`, so `sub_t[p] = 1` and `sub_t[p + 1] = 0` identically. Therefore the
         carry into bit `p + 1` is `c_{p + 1} = (~sub_t[p]) ∨ c_p = c_p`, and bit `p + 1` equals
         `(B − 1)[p + 1] ⊕ (~sub_t[p + 1]) ⊕ c_{p + 1} = 1 ⊕ 1 ⊕ c_p = c_p`.
       - Combining both cases yields the exact universal formulas `bit_p = (~sub_t[p]) ⊕ (~c_p)` and
         `bit_{p + 1} = par ∧ c_p`.
   - Finally `d_{12} = MUX(ge_hm1, d_{12,c1}, d_{12,r})`. At `(p = 10, k = 652)`, `build_core_6kp4` uses `263` gates,
     `0` NOTs, and `0` ODCs!

#### 3.2c Modular addition (`build_add_mod_B_clean`), split-half one-hot decoders (`build_onehot_gen_clean`), and triple OR

Compute `v = (a + d_1) mod B` (`max_d = hm1 = 3k + 1`, `82` gates at `k = 652`) and `w = (a + d_{12}) mod B`
(`max_d = 4k + 2`, `86` gates at `k = 652`) using carry-reuse modular addition `build_add_mod_B_clean`: form
`s = a + d` (`w_s = bit_length(B − 1 + max_d)` bits), compute carries `c_i` and carry-out `ge = [s ≥ B]` of
`s + (2^{w_s} − B)`, and output `(~ge) ∧ s[i]` when `max_d − 1 < 2^i` else `s[i] ⊕ (ge ∧ (kb_i ⊕ c_i))`.
Decode `a, v, w ∈ [B]` via the balanced split-half one-hot decoder `build_onehot_gen_clean(B)` (`4,104` gates each at
`B = 3,916`, `0` ODCs exhaustively over all `3,916` inputs), and combine `oh[blk] = (sel_0[blk] ∨ sel_1[blk]) ∨ sel_2[blk]`
for `blk ∈ [B]` (`2 B = 7,832` OR gates). Total at `(p = 10, k = 652)`: `GQ_unrank_6kp4(10, 652) = 21,562` gates,
`G_Q = 21,562 + 3,916 = 25,478` gates (`0` NOTs, `0` ODCs).

### 3.3 Answer: `G_{A,j} = 4 · n_0 + 4 · C(B − 1, 2) − B`

`build_answer_6kp4(k)` computes all `B` partial derivatives `∇F(q_j)` via the exact 3-stage factored schedule:
1. For every `0 ≤ b_1 < b_2 < B − 1`, accumulate `U[b_1, b_2] = ⊕_{b_3 = b_2 + 1}^{B − 1} (x[b_1, b_2, b_3] ∧ q[b_3])`.
   There are `n_0` ANDs and `n_0 − C(B − 1, 2)` XORs (`2 n_0 − C(B − 1, 2)` gates).
2. For every `1 ≤ b_2 < b_3 < B`, accumulate `V[b_2, b_3] = ⊕_{b_1 = 0}^{b_2 − 1} (x[b_1, b_2, b_3] ∧ q[b_1])`.
   There are `n_0` ANDs and `n_0 − C(B − 1, 2)` XORs (`2 n_0 − C(B − 1, 2)` gates).
3. For each `blk ∈ [B]`, accumulate `a_j[blk]` as the XOR of:
   - `U[blk, b_2] ∧ q[b_2]` over `blk < b_2 < B − 1` (`max(0, B − 2 − blk)` terms),
   - `U[b_1, blk] ∧ q[b_1]` over `0 ≤ b_1 < blk` when `blk ≤ B − 2` (`blk` terms if `blk ≤ B − 2`, `0` if `blk = B − 1`),
   - `V[b_2, blk] ∧ q[b_2]` over `1 ≤ b_2 < blk` (`max(0, blk − 1)` terms).
   Check the total number of terms summed across all `blk ∈ [B]`:
   - Every `U[b_1, b_2]` (`0 ≤ b_1 < b_2 < B − 1`) appears twice (`blk = b_1` and `blk = b_2`): `2 C(B − 1, 2)` terms.
   - Every `V[b_2, b_3]` (`1 ≤ b_2 < b_3 < B`) appears once (`blk = b_3`): `C(B − 1, 2)` terms.
   - Total terms = `3 C(B − 1, 2)` AND gates and `3 C(B − 1, 2) − B` XOR gates (every `blk` has `≥ B − 2 ≥ 1` terms):
     `6 C(B − 1, 2) − B` gates.
Summing Stages 1–3 gives `2 (2 n_0 − C(B − 1, 2)) + 6 C(B − 1, 2) − B = 4 n_0 + 4 C(B − 1, 2) − B` gates (`0` NOTs).
Every `U[b_1, b_2]` and `V[b_2, b_3]` is a distinct linear combination of independent inputs `x` multiplied by `q`,
and every output bit `a_j[blk]` depends non-trivially on every term, so every gate is §5 kind-3 irredundant.

### 3.4 Reconstruct: `G_R = 3 · B − 1`

`build_reconstruct(B)` computes `⊕_{blk = 0}^{B − 1} (oh[blk] ∧ (a_1[blk] ⊕ a_2[blk]))` using `B` XOR gates, `B` AND
gates, and `B − 1` accumulation XOR gates: exact `3 B − 1` gates (`11,747` at `B = 3,916`, `0` NOTs, `0` global ODCs).

---

## 4. Verification summary (`costs.py` `small_case_test`)

Running `costs.py` with `{"mode": "small_case_test"}` under `python3 -W error` verifies:
1. **Exhaustive all-valid-input `Unrank` verification (`verify_exhaustive_unrank`, §8.5)**: evaluates the
   procedure-defined index-only circuit `build_unrank_6kp4` on **100% of ALL valid inputs `i ∈ {0, …, C(B, 3) − 1}`**
   (zero coin inputs, zero sampling) across four complete small parameter sets covering **100% of branches** of
   production `(p = 10, k = 652)` including the recursive `_gated` (`cnt > 2`) branch of `build_onehot_gen_clean`
   (`branches_covered = true`, `27` branches):
   - `(p = 4, k = 9)` (`B = 58`): ALL `30,856` inputs + **exhaustive 0-ODC scan over ALL `30,856` inputs**;
   - `(p = 5, k = 17)` (`B = 106`): ALL `192,920` inputs;
   - `(p = 5, k = 18)` (`B = 112`): ALL `227,920` inputs;
   - `(p = 5, k = 19)` (`B = 118`, `118 mod 8 = 6`): ALL `266,916` inputs (exercises recursive `_gated` `cnt > 2`);
   totaling `718,612` exhaustive all-valid-input evaluations, plus exact verification of `GQ = GQ_unrank + B` and
   bijectivity onto all `C(B, 3)` 3-subsets.
2. **Exact `Answer` gate count (`build_answer_6kp4(9)`), end-to-end 2-server PIR execution, and honest-execution
   GLOBAL ODC audit on `Reconstruct(58)`** (`173` gates, `0` global ODCs).
3. **Production `(p = 10, k = 652, B = 3,916)` zero-ODC sub-module audits**: `divmod(3916) + divmod(1957)`,
   `build_core_6kp4(10, 652)` (`263` gates), `add_mod_B(d_1)` (`82` gates), `add_mod_B(d_{12})` (`86` gates),
   **exhaustive functional equality AND 0-ODC audit on `build_onehot_gen_clean(3,916)` over ALL `3,916` inputs**
   (`4,104` gates), and exact equality `build_query_6kp4(10, 652).size(oh + q2) == GQ_unrank_6kp4(10, 652) + 3,916 == 25,478` (`0` NOTs).

---

## 5. Relation to published work (§8 item 6)

The degree-3 partial-derivative two-server PIR scheme originates with Woodruff and Yekhanin (2005) and Beimel, Ishai,
Kushilevitz, and Raymond (2002), achieving per-server communication `2 B = O(n^{1/3})` via multilinear degree-3
polynomials over `F_2` with `B` variables (`C(B, 3) ≥ n`) and `0` server preprocessing (`S = n_0`).

What is new in `wy-k3-cyclic-6kp4` is: (1) exploiting `B = 6k + 4 ≡ 1 (mod 3)` (`gcd(B, 3) = 1`) so that the cyclic
translation group `Z_B` acts freely on all `C(B, 3)` 3-subsets, decomposing them into an exact `(3k + 1) × (2k + 1)`
orbit rectangle with zero holes and a closed-form 3-case bijection (Lemma 1); (2) realizing the entire index-only
unranking circuit `build_unrank_6kp4` with zero standalone NOTs and zero ODCs using canonical restoring constant-divisor
division `build_divmod_const_clean`, bit-prefix-folded 3-case gap core `build_core_6kp4`, carry-reuse modular addition
`build_add_mod_B_clean`, and balanced split-half one-hot decoding `build_onehot_gen_clean`, eliminating `O(B)` colex
combinatorial unranking; and (3) instantiating `B = 3,916` (`L_blk = 1`), the minimum integer `B` satisfying
`C(B, 3) ≥ 10^{10}` (`C(3,915, 3) = 9,998,645,090 < 10^{10} < 10,001,013,660 = C(3,916, 3)`), achieving exact
per-server communication `C = 2 B = 7,832` bits with `L = 37,225` client gates.
