# 1D Four-Russians Block-Striped Tiled Cyclic `K_{2^p}^{(3)}` Woodruff–Yekhanin Two-Server PIR (`wy-kb3-1d-tile`) at `n = 10^{10}`

> Written against `rules.md` revision 6.4, sections 2 to 8. This scheme combines our free `Z_{2^p}` cyclic-orbit
> `K_{2^p}^{(3)}` Woodruff–Yekhanin client architecture (`odd p ≥ 5`, `B = 2^p`, `t ≥ 2`, `L_blk = 2^t`) with a
> 1D Four-Russians server preprocessing and transposed descending-width power-of-two block-striped storage layout
> (`0` addressing gates, `0` standalone NOT gates, `0` ODCs). Every cost below is exact for the circuits constructed
> in `costs.py`.

Notation. `w = 32,768 = 2^{15}` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` outside `0 ≤ b ≤ a`).
`[N] = {0, …, N − 1}`. All bit arithmetic is over `F_2`: `⊕` is XOR, `∧` is AND, `∨` is OR.

---

## 0. The theorem

**Theorem (`wy-kb3-1d-tile`).** Let `p ≥ 5` be an odd integer, `t ≥ 2` an integer, and `K` an integer with
`1 ≤ K ≤ 2^{t − 1}`. Put `B = 2^p`, `L_blk = 2^t`, `m = B · L_blk`, `H = C(B, 3)`, `n_0 = H · L_blk^3`,
`g_lo = ⌊L_blk / K⌋ ≥ 2`, `r_hi = L_blk mod K`, `g_hi = g_lo + 1`, and
`Q_G = r_hi · 2^{g_hi} + (K − r_hi) · 2^{g_lo}`. For each block `b ∈ [B]`, define

    E(b) = (C(b, 2) + C(B − 1 − b, 2)) · L_blk^2,     r(b) = ⌈E(b) / w⌉,     M_{1D} = Σ_{b=0}^{B−1} r(b),

and `tail_bits = min_{b ∈ [B]} (((E(b) − 1) mod w) + 1)`. Let `GDec(1) = 2`, `Dec_pow2(1) = 0`, and for `k ≥ 2`,
`Dec_pow2(k) = Dec_pow2(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k` and `GDec(k) = GDec(⌊k/2⌋) + Dec_pow2(⌈k/2⌉) + 2^k`.
Then there is a two-server information-theoretic PIR scheme (`wy-kb3-1d-tile`) for databases of `n_0` bits, with
perfect correctness (`ε_c = 0`, `kc = p`) and perfect one-server privacy (`ε_p = 0`, `kp = p`), whose circuits
have, for each server `j ∈ {1, 2}`:

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `(M_{1D} · Q_G − 1) · w + tail_bits` |
| `R_j` (read nodes) | `K · M_{1D}` |
| `B_j` (distinct blocks read) | `K · M_{1D}` |
| `U_j` (distinct stored bits used) | `2 · K · H · L_blk^2` |
| `G_{A,j}` (answer gates) | `2 · K · H · L_blk^2 + 4 · C(B − 1, 2) · L_blk^2 − m` |
| `G_{P,j}` (preprocessing gates) | `2 · H · L_blk^2 · (Q_G − K − L_blk)` |
| `C_{q,j}`, `C_{a,j}` (message lengths) | `m`, `m` |

and, for the client:

    G_Q = U_cyclic(p) + 2 · B + (4 · B + 2) · t + B · GDec(t) + m,
    G_R = 3 · m − 1,

where `U_cyclic(p)` is the submission's sole procedure-defined gate count: the exact reachable gate count of the
zero-NOT, zero-ODC index-only cyclic 3-subset unranking circuit `build_cyclic_unrank3_into(p)` (`s ∈ [H) ↦ (sel_0, sel_1, sel_2)`,
zero coin inputs) in §3.2 and `costs.py`.

Hence the scored costs of a native point are:

    W = w · K · M_{1D} + 2 · K · H · L_blk^2 + 4 · C(B − 1, 2) · L_blk^2 − m,
    S = (M_{1D} · Q_G − 1) · w + tail_bits,
    C = 2 · m,
    L = U_cyclic(p) + 2 · B + (4 · B + 2) · t + B · GDec(t) + 4 · m − 1,
    P = S + 2 · H · L_blk^2 · (Q_G − K − L_blk),

with `ε_c = ε_p = 0` (`perfect`).

**Corollary (Headline point `p5_t7_K8` at `n = 10^{10}`, `pad`).** Instantiating `p = 5` (`B = 32, H = 4,960,
U_cyclic(5) = 253`), `t = 7` (`L_blk = 128, m = 4,096, GDec(7) = 158`), and `K = 8` (`g_lo = g_hi = 16, r_hi = 0,
Q_G = 8 · 2^{16} = 524,288`) yields `n_0 = 4,960 · 128^3 = 10,401,873,920 ≥ 10^{10}`, `M_{1D} = 4,976`,
`tail_bits = 16,384`, `R_j = B_j = 39,808`, `U_j = 1,300,234,240`, `G_{A,j} = 1,330,704,384`,
`G_{P,j} = 85,190,047,170,560`, `G_Q = 253 + 64 + 910 + 5,056 + 4,096 = 10,635`, and `G_R = 12,287`. Satisfying
`5 · 10^9 ≤ S ≤ 10^{14}`, padding to `n = 10^{10}` (`rules.md` §5.3) achieves exact scored costs:

    W = 2,635,132,928,
    S = 85,487,029,043,200,
    C = 8,192,
    L = 22,922   (G_Q = 10,635, G_R = 12,287),
    P = 170,677,076,213,760,

with `W · L = 60,402,516,975,616` and `W · C = 21,587,008,946,176`.

---

## 1. Cyclic-orbit bijection, degree-3 polynomial, and 1D transposed block-striped storage

### 1.1 Free `Z_{2^p}` cyclic-orbit bijection (`odd p ≥ 5`)

Because `B = 2^p` satisfies `gcd(B, 3) = 1`, `Z_B` acts freely on all `H = C(B, 3)` unordered 3-subsets of `Z_B`,
decomposing them into `M(B) = (B − 1)(B − 2) / 6` orbits. For odd `p ≥ 5`, `h = B / 2 = 2^{p − 1}`,
`q = (B − 2) / 3` is an even integer, `K_max = q / 2 = (h − 1) / 3`, and `M(B) = h · q − K_max` identically.
Decompose `i ∈ [n_0)` in pure power-of-two LSB order (`0` division gates):

    i = a_0 + L_blk · (a_1 + L_blk · (a_2 + L_blk · s)),   a_0, a_1, a_2 ∈ [L_blk],   s ∈ [H),

and slice `s = a + B · (x + h · y)` (`a ∈ [B]`, `x ∈ [h]`, `y ∈ [q]`, `k = ⌊y / 2⌋ + 1 ∈ [1, K_max]`, `par = y mod 2`).
The 4-case closed-form bijection `ref_cyclic_triple(s, p)` maps `s` bijectively to `(u, v, w) = (a, (a + d_1) mod B,
(a + d_1 + d_2) mod B)`:
1. `x < h − k`: `(d_1, d_2) = (y + 1, x + 1)`.
2. `x ≥ h − k, par = 0`: `(d_1, d_2) = (h − k, h − x)`.
3. `x > h − k, par = 1`: `(d_1, d_2) = (h − k, k + h − x)`.
4. `x = h − k, par = 1`: `(d_1, d_2) = (h − K_max, K_max + k)`.

Every canonical triple `(d_1, d_2, d_3 = B − d_1 − d_2)` satisfies `1 ≤ d_1 < d_3` and `1 ≤ d_2 ≤ d_3`, uniquely
identifying each of the `M(B)` orbits, and `s ∈ [H) ↦ {u, v, w}` is a bijection onto all `C(B, 3)` 3-subsets of `Z_B`.
Identify each database bit `x[i]` with the coefficient of the homogeneous degree-3 multilinear monomial
`q[u, a_0] · q[v, a_1] · q[w, a_2]` in the polynomial `F(q)` over `F_2` (`q ∈ {0, 1}^{B · L_blk}`). Re-indexing each
unordered triple `{u, v, w}` in sorted order `0 ≤ b_1 < b_2 < b_3 < B` with matching permuted coordinates
`(x_1, x_2, x_3) ∈ [L_blk]^3`, `F(q) = ⊕_{b_1 < b_2 < b_3} ⊕_{x_1, x_2, x_3} x[b_1, b_2, b_3, x_1, x_2, x_3] · q[b_1, x_1] q[b_2, x_2] q[b_3, x_3]`.

### 1.2 1D Four-Russians chunking and transposed power-of-two block-striped layout (`0` addressing gates)

Recall the 3-stage factored gradient `∇F(q)`:
- **Stage 1 (`U`):** for every `0 ≤ b_1 < b_2 ≤ B − 2` and `(x_1, x_2) ∈ [L_blk]^2`,
  `U[b_1, b_2, x_1, x_2] = ⊕_{b_3 = b_2 + 1}^{B − 1} ⊕_{x_3 ∈ [L_blk]} x[b_1, b_2, b_3, x_1, x_2, x_3] · q[b_3, x_3]`.
- **Stage 2 (`V`):** for every `1 ≤ b_2 < b_3 ≤ B − 1` and `(x_2, x_3) ∈ [L_blk]^2`,
  `V[b_2, b_3, x_2, x_3] = ⊕_{b_1 = 0}^{b_2 − 1} ⊕_{x_1 ∈ [L_blk]} x[b_1, b_2, b_3, x_1, x_2, x_3] · q[b_1, x_1]`.
- **Stage 3 (`D = ∇F`):** for every `(blk, xp) ∈ [B] × [L_blk]`,
  `D[blk, xp] = (⊕_{b_2 > blk} ⊕_{x_2} U[blk, b_2, xp, x_2] · q[b_2, x_2]) ⊕ (⊕_{b_1 < blk} ⊕_{x_1} U[b_1, blk, x_1, xp] · q[b_1, x_1]) ⊕ (⊕_{1 ≤ b_2 < blk} ⊕_{x_2} V[b_2, blk, x_2, xp] · q[b_2, x_2])`.

Partition each block `b ∈ [B]`'s `L_blk` coordinates into `K` contiguous chunks `ch ∈ [K]` of balanced widths
`g_0 = … = g_{r_hi − 1} = g_hi = ⌊L_blk / K⌋ + 1` and `g_{r_hi} = … = g_{K − 1} = g_lo = ⌊L_blk / K⌋ ≥ 2`, with
starting offsets `start(ch) = Σ_{u < ch} g_u`. For a fixed block `b` and chunk `ch`, the `g_{ch}`-bit query vector
`v = q_j[b, ch] ∈ {0, 1}^{g_{ch}}` multiplies **every** Stage-1 target `(b_1, b_2, x_1, x_2)` with `b_1 < b_2 < b`
(`C(b, 2) · L_blk^2` targets) AND **every** Stage-2 target `(b_2, b_3, x_2, x_3)` with `b < b_2 < b_3`
(`C(B − 1 − b, 2) · L_blk^2` targets). Concatenating both target vectors yields a bit-vector of length

    E(b) = (C(b, 2) + C(B − 1 − b, 2)) · L_blk^2,       Σ_{b=0}^{B−1} E(b) = 2 · C(B, 3) · L_blk^2 = 2 · H · L_blk^2.

Partition the `E(b)` bits into `r(b) = ⌈E(b) / w⌉` slices `s ∈ [r(b)]` (slices `s < r(b) − 1` hold `w = 32,768` bits;
slice `s = r(b) − 1` holds `tail(b) = ((E(b) − 1) mod w) + 1` bits). For each `(b, ch, s)`, store a standalone
**transposed power-of-two sub-table `T[b, ch, s]`** of exactly `2^{g_{ch}}` 4 KiB blocks: block `v ∈ {0, 1}^{g_{ch}}`
stores the `s`-th slice of the linear combinations `⊕_{o=0}^{g_{ch} − 1} v_o · x[…, start(ch) + o]`.

Sort all `K · M_{1D}` sub-tables `(b, ch, s)` in **descending order of `g_{ch}`**, placing a final slice
`(b*, K − 1, r(b*) − 1)` with `tail(b*) = tail_bits` **last** (`subtable_layout_1d` in `costs.py`):
- Because `2^{g_hi} = 2 · 2^{g_lo}`, every sub-table's base block offset is a compile-time multiple of its own
  power-of-two size `2^{g_{ch}}`. Hence computing every read address `base(b, ch, s) | q_j[b, ch]` is pure bit
  concatenation (**`0` addressing gates**!).
- Total blocks stored across all sub-tables: `Σ_{b, ch} r(b) · 2^{g_{ch}} = M_{1D} · Q_G`.
- Trimming the very last block of the last sub-table to `tail_bits` gives exact storage
  `S_j = (M_{1D} · Q_G − 1) · w + tail_bits`.
- **Why 1 record per block on every slice `s = r(b) − 1` is minimal-`W` (§5 kind 1):** Even when `tail(b) ≤ w / 2`
  (e.g., `tail(b) = 16,384` at `p = 5, t = 7` for odd `C(b, 2) + C(31 − b, 2)`), different blocks `b ≠ b'` or chunks
  `ch ≠ ch'` depend on distinct query slices `q_j[b, ch]`, so their final slices cannot share a block read; and
  packing two values `v, v'` of the same `(b, ch)` into one block saves zero reads while adding a `3 · tail(b)`-gate
  MUX per read, strictly increasing `W`. Keeping `v = 0` inside each `2^{g_{ch}}`-block sub-table avoids a
  non-power-of-two multiplier and `w`-bit zero-masking AND gates on every read.

---

## 2. Protocol, correctness (`ε_c = 0`), and one-server privacy (`ε_p = 0`)

- **Preprocess (`Preprocess_1, Preprocess_2`):** Both servers independently compute all `K · M_{1D}` sub-tables
  `T[b, ch, s]` via the 1D subset-XOR schedule `build_preprocess_1d_chunk` (§3.1).
- **Query (`Query(i; u)`):** Identical to `wy-kb3-cyclic`: given `i ∈ [n_0)` and uniform `u ∈ {0, 1}^m`, compute the
  weight-3 indicator `oh ∈ {0, 1}^m` (active at `(u, a_0), (v, a_1), (w, a_2)`) and `q_2 = u ⊕ oh`. Send `q_1 = u` to
  Server 1 (free wiring), `q_2` to Server 2 (`C_{q,1} = C_{q,2} = m`), and retain `oh`.
- **Answer (`Answer_j(q_j)`):** Server `j` issues `R_j = B_j = K · M_{1D}` statically distinct single-block reads
  (one per `(b, ch, s)` at address `base(b, ch, s) | q_j[b, ch]`, `0` addressing gates), reading
  `U_j = Σ_{b, ch} E(b) = K · Σ_b E(b) = 2 · K · H · L_blk^2` useful bits, and runs `build_answer_1d` (§3.3) to output
  `a_j = ∇F(q_j) ∈ {0, 1}^m` (`C_{a,1} = C_{a,2} = m`).
- **Reconstruct (`Reconstruct(oh, a_1, a_2)`):** Output `⊕_{q=0}^{m−1} (oh[q] ∧ (a_1[q] ⊕ a_2[q]))`.

**Correctness (`ε_c = 0`):** For every `(b_1, b_2, x_1, x_2)`, the XOR of the `(B − 1 − b_2) · K` bits fetched from
`T[b_3, ch_3]` (`b_3 > b_2`, `ch_3 ∈ [K]`) equals `⊕_{b_3 > b_2} ⊕_{ch_3} ⊕_{o=0}^{g_{ch_3} − 1} q_j[b_3, start(ch_3)+o] · x[b_1, b_2, b_3, x_1, x_2, start(ch_3)+o] = U[b_1, b_2, x_1, x_2](q_j)` identically, and symmetrically Stage 2 produces
exact `V[b_2, b_3, x_2, x_3](q_j)`. Hence Stage 3 computes the exact gradient `a_j = ∇F(q_j)`. For target support
`Q = {(u, a_0), (v, a_1), (w, a_2)}` (`|Q| = 3`), every monomial `T ≠ Q` has `|T ∩ Q| ∈ {0, 1, 2}` and cancels
identically in `⊕_{q ∈ Q} (∂F/∂q(u) ⊕ ∂F/∂q(u ⊕ 1_Q))`, while `T = Q` evaluates to `1`, returning `x[i]` with
probability `1`.

**Privacy (`ε_p = 0`):** `q_1 = u` and `q_2 = u ⊕ oh` are each marginally uniform on `{0, 1}^m` for every `i ∈ [n_0)`.

---

## 3. Exact gate counts and §5 kind-3 irredundancy

All circuits use only 2-input `B_2` gates with **zero standalone NOT gates**.

### 3.1 Preprocess: `G_{P,j} = 2 · H · L_blk^2 · (Q_G − K − L_blk)`

For each block `b ∈ [B]`, chunk `ch ∈ [K]` (width `g = g_{ch}`), and each of the `E(b)` target bits in `T[b, ch]`,
`build_preprocess_1d_chunk` computes all `2^g` subset XORs of the `g` independent database inputs `x_0, …, x_{g−1}`:
- `mask = 0`: constant `0` (`0` gates);
- Hamming weight `1` (`g` masks): input wires directly (`0` gates);
- Hamming weight `≥ 2` (`2^g − 1 − g` masks): `out[mask] = out[mask ^ lsb] ⊕ out[lsb]` (`1` XOR gate each).

Summing `2^{g_{ch}} − 1 − g_{ch}` over `ch ∈ [K]` yields `Q_G − K − L_blk` XOR gates per bit of `E(b)`. Summing over
all `Σ_b E(b) = 2 · H · L_blk^2` independent target bits yields exact
`G_{P,j} = 2 · H · L_blk^2 · (Q_G − K − L_blk)`. Every gate computes a distinct non-trivial XOR of `≥ 2` independent
database bits and feeds an output directly, so every gate is strictly §5 kind-3 irredundant (`0` global ODCs).

### 3.2 Query: `G_Q = U_cyclic(p) + 2 · B + (4 · B + 2) · t + B · GDec(t) + m`

`build_query_cyclic(p, t)` cascades five zero-NOT stages:
1. **Cyclic 3-subset unranking (`build_cyclic_unrank3_into(p)`):** the submission's sole procedure-defined count
   `U_cyclic(p)` (`253` gates at `p = 5`, `0` NOTs, `0` global ODCs across all `4,960` valid inputs `s ∈ [4,960)`).
   Inputs are strictly `s ∈ [H)` (zero coin inputs).
2. **Coordinate differences (`2 t` gates):** `d_{01}[j] = a_0[j] ⊕ a_1[j]`, `d_{02}[j] = a_0[j] ⊕ a_2[j]` (`j ∈ [t]`).
3. **Per-block enable & coordinate routing (`2 B + 4 B t` gates):** for each `blk ∈ [B]`,
   `en[blk] = (sel_0[blk] ∨ sel_1[blk]) ∨ sel_2[blk]` (`2` ORs) and
   `idx_u[blk, j] = (a_0[j] ⊕ (sel_1[blk] ∧ d_{01}[j])) ⊕ (sel_2[blk] ∧ d_{02}[j])` (`4 t` gates).
4. **Per-block gated power-of-two one-hot decoding (`B · GDec(t)` gates):** `_lgdec_pow2(en[blk], idx_u[blk])` uses
   exact `GDec(t)` gates per block (`0` NOTs, `0` global ODCs for `t = 1..7`; `GDec(7) = 158`).
5. **Disjoint one-time-pad coin masking (`m` gates):** `q_2[j] = u[j] ⊕ oh[j]` (`j ∈ [m]`). Since each `u[j]` is an
   independent fresh coin wire and each `oh[j]` is non-constant, all `m` XOR gates are distinct and irredundant.

Total: `G_Q = U_cyclic(p) + 2 B + (4 B + 2) t + B · GDec(t) + m` (`10,635` gates at `p = 5, t = 7`, `0` NOTs).

### 3.3 Answer: `G_{A,j} = 2 · K · H · L_blk^2 + 4 · C(B − 1, 2) · L_blk^2 − m`

`build_answer_1d(p, t, K)` computes `∇F(q_j)` in three stages (`0` addressing gates, `0` NOTs):
1. **Stage 1 (`U`):** For each of the `C(B − 1, 2) · L_blk^2` pairs `(b_1 < b_2 ≤ B − 2, x_1, x_2)`, XOR the
   `(B − 1 − b_2) · K` fetched bits from `T[b_3, ch_3]` (`b_3 > b_2`, `ch_3 ∈ [K]`). Total XOR gates:
   `Σ_{b_1 < b_2} L_blk^2 ((B − 1 − b_2) K − 1) = K · H · L_blk^2 − C(B − 1, 2) · L_blk^2`.
2. **Stage 2 (`V`):** For each of the `C(B − 1, 2) · L_blk^2` pairs `(1 ≤ b_2 < b_3, x_2, x_3)`, XOR the
   `b_2 · K` fetched bits from `T[b_1, ch_1]` (`b_1 < b_2`, `ch_1 ∈ [K]`). Total XOR gates:
   `Σ_{b_2 < b_3} L_blk^2 (b_2 K − 1) = K · H · L_blk^2 − C(B − 1, 2) · L_blk^2`.
3. **Stage 3 (`D = ∇F`):** Exactly `3 C(B − 1, 2) L_blk^2` AND gates and `3 C(B − 1, 2) L_blk^2 − m` XOR gates
   (`6 C(B − 1, 2) L_blk^2 − m` gates), identical to the factored degree-3 gradient.

Summing Stages 1–3 gives `2 K H L_blk^2 + 4 C(B − 1, 2) L_blk^2 − m` gates (`1,330,704,384` at `p = 5, t = 7, K = 8`).
Every fetched bit is an independent linear form of disjoint database chunks and enters exactly one XOR tree, and
every Stage-3 term depends on distinct `(U, q)` or `(V, q)` pairs, so every gate is §5 kind-3 irredundant.

### 3.4 Reconstruct: `G_R = 3 · m − 1`

`build_reconstruct(m)` computes `⊕_{q=0}^{m−1} (oh[q] ∧ (a_1[q] ⊕ a_2[q]))` in exact `3 m − 1` gates (`12,287` at
`m = 4,096`, `0` NOTs, `0` global ODCs).

---

## 4. Verification summary (`costs.py` `small_case_test`)

Running `costs.py` with `{"mode": "small_case_test"}` under `python3 -W error` verifies:
1. **Exhaustive all-valid-input verification (§8.5)** of the sole procedure-defined circuit
   `build_cyclic_unrank3_into(5)` across **ALL `4,960` valid inputs `s ∈ [4,960)`** (100% of input domain, zero coin
   inputs) + **FULL GLOBAL `0`-ODC check** (`253` gates), plus `p = 7` orbit verification (`2,667` orbits), exact
   `GQ_formula(5, t) == build_query_cyclic(5, t).size(oh + q2)` for `t ∈ {2, 7}` (`10,635` gates), exhaustive FULL
   GLOBAL `0`-ODC check on `_lgdec_pow2(t = 1..7)`, and **100% branch coverage** (`branches_covered = true`).
2. **1D Four-Russians Preprocess verification**: exhaustive functional + FULL GLOBAL `0`-ODC checks on
   `build_preprocess_1d_chunk` for `g ∈ {2, 3, 4}`, plus exact gate count at production `g = 16` (`65,519` XOR gates, `0` NOTs).
3. **Transposed descending-width power-of-two layout verification (`subtable_layout_1d`)**: exact power-of-two base
   alignment (`0` addressing gates) and exact `tail_bits` verified on both small `(5, 2, 2)` and full production
   `(5, 7, 8)` (`39,808` sub-tables, `M_{1D} · Q_G = 2,608,857,088` blocks).
4. **Complete gate-level `Answer_1d(5, 2, 2)` (`347,072` gates, `0` NOTs), full end-to-end 2-server PIR execution**
   connecting compiled `Query(5, 2)` + 1D table lookups + compiled `Answer_1d(5, 2, 2)` + compiled `Reconstruct(128)`,
   and honest-execution **FULL GLOBAL `0`-ODC check on `Reconstruct(64)`** (`191` gates).

---

## 5. Relation to published work (§8 item 6)

The degree-3 partial-derivative two-server PIR scheme originates with Woodruff and Yekhanin (2005) and Beimel, Ishai,
Kushilevitz, and Raymond (2002), and Four-Russians table-lookup preprocessing for matrix-vector / polynomial
evaluation over `F_2` originates with Arlazarov, Dinic, Kronrod, and Faradzev (1970) and preprocessing PIR with
Beimel, Ishai, and Malkin (2000).

What is new in `wy-kb3-1d-tile` is combining the free `Z_{2^p}` cyclic-orbit `K_{2^p}^{(3)}` client circuits
(`C = 8,192, L = 22,922` at `p = 5, t = 7`) with a **1D Four-Russians transposed power-of-two block-striped server
architecture** that jointly packs Stage-1 (`U`) and Stage-2 (`V`) targets sharing each query chunk `q_j[b, ch]` into
`r(b) = ⌈E(b) / w⌉` independent power-of-two sub-tables `T[b, ch, s]` (`2^{g_{ch}}` blocks each), sorted by
descending chunk width `g_{ch}` (`0` addressing gates, exact `tail_bits` trimming). Unlike 2D pair-table tiling
(whose storage scales quadratically as `Q_G^2` and forces small `m` and larger `C, L`), 1D tiling scales linearly in
`Q_G`, preserving minimal `C = 8,192` and `L = 22,922` while reducing server work `W` by `19.75×` (to `2.635B`) within
`S = 85.49T ≤ 10^{14}`.
