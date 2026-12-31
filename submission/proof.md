# Woodruff–Yekhanin 3D-Cube Trilinear Two-Server PIR (`wy-cube-3d`) at n = 10^10

> Written against `rules.md` revision 6.4, sections 2 to 8. This submission gives a zero-preprocessing (`G_P,j = 0`,
> `S = P = n0`), ultra-low-communication, ultra-low-client-work two-server PIR scheme based on a 3D trilinear
> polynomial over F₂ with factored server partial-derivative evaluation, range-aware ODC-irredundant binary-to-one-hot
> decoding (`Dec`), and XOR-first one-hot client reconstruction. Every cost below is exact for the circuits described.
> `costs.py` evaluates the cost theorem (§5), verifies `Query`, `Answer`, `Reconstruct`, and end-to-end protocol
> correctness in `small_case_test()`, and lists 6 native points at `n = 10^10` (§6).

Notation. `w = 32768` (one 4 KiB block). `[k] = {0, …, k − 1}`. All bit arithmetic is over F₂: `⊕` is XOR, `∧` is
AND. For `m ≥ 1`, `e_t ∈ {0,1}^m` is the `t`-th standard basis vector (`(e_t)_u = [u = t]`).

## 0. The theorem

**Theorem.** Let `e_1, e_2, m_3` be integers with `e_1 ≥ 2`, `e_2 ≥ 2`, and `m_3 ≥ 4`. Put `m_1 = 2^{e_1}`,
`m_2 = 2^{e_2}`, `M = m_1 + m_2 + m_3`, and `n_0 = m_1 · m_2 · m_3`. There is a two-server PIR scheme for databases
of `n_0` bits, with perfect correctness (`ε_c = 0`) and perfect one-server privacy (`ε_p = 0`), whose circuits have,
for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `n_0 = m_1 m_2 m_3` |
| `R_j` (read nodes) | `⌈n_0 / w⌉` |
| `B_j` (distinct blocks read) | `⌈n_0 / w⌉` |
| `U_j` (distinct stored bits used) | `n_0` |
| `G_A,j` (answer gates) | `4 m_1 m_2 m_3 + 3 m_1 m_2 + m_2 m_3 − m_1 − m_2 − m_3` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j`, `C_a,j` (message lengths) | `M`, `M` |

and, for the client,

    G_Q = Q(e_1, e_2, m_3) = Dec(m_1) + Dec(m_2) + Dec(m_3) + M,
    G_R = 3·M − 1,

where `Dec(m)` is the exact gate count of the deterministic range-aware one-hot decoder `build_onehot_lits` of §4.2
(a procedure-defined count computed exactly by `costs.py`). Hence the scored costs of a native point are

    W = w·⌈n_0 / w⌉ + 4 m_1 m_2 m_3 + 3 m_1 m_2 + m_2 m_3 − M,
    S = n_0,
    C = 2·M,
    L = Q(e_1, e_2, m_3) + 3·M − 1,
    P = n_0,

with error bounds `ε_c = ε_p = 0` (`perfect`).

**Corollary (Headline padded candidate at `n = 10^10`).** Setting `e_1 = 11` (`m_1 = 2,048`), `e_2 = 11`
(`m_2 = 2,048`), `m_3 = 2,385` gives `n_0 = 2,048 · 2,048 · 2,385 = 10,003,415,040 ≥ 10^{10}` (`M = 6,481`,
`⌈n_0 / w⌉ = 305,280`, `Dec(2048) = 2,184`, `Dec(2385) = 3,435`, `G_Q = 14,284`, `G_R = 19,442`). Padding to
`n = 10^{10}` per `rules.md` §5.1 satisfies `5·10^9 ≤ S ≤ 10^{14}` (and `S ≤ 1.1·n`), has perfect correctness and
perfect privacy, and achieves exact scored costs:

    W = 50,034,536,111,
    S = 10,003,415,040,
    C = 12,962,
    L = 33,726,
    P = 10,003,415,040.

Compared with the challenge's 5-axis trade-off space, this zero-preprocessing point achieves `C = 12,962` bits,
`L = 33,726` gates, `C·L = 437,156,412`, and `S = P = 10,003,415,040` (`≤ 1.1·n`).

## 1. The scheme

**Index.** The index `i ∈ [n_0]` arrives as `ℓ = ⌈log₂ n_0⌉ = e_1 + e_2 + ⌈log₂ m_3⌉` binary wires (LSB first).
Because `m_1 = 2^{e_1}` and `m_2 = 2^{e_2}` are powers of two, writing `i = a* + m_1·(b* + m_2·c*)` with
`a* ∈ [m_1]`, `b* ∈ [m_2]`, `c* ∈ [m_3]` splits the wire vector by wiring alone (`0` gates):
- `a*` is wires `i[0 .. e_1 − 1]`,
- `b*` is wires `i[e_1 .. e_1 + e_2 − 1]`,
- `c*` is wires `i[e_1 + e_2 .. ℓ − 1]`.

**Trilinear polynomial.** View the database `x ∈ {0,1}^{n_0}` as a 3D array `x[a, b, c] = x_{a + m_1·(b + m_2·c)}`
for `(a, b, c) ∈ [m_1] × [m_2] × [m_3]`. Define the trilinear polynomial over F₂:

    F(u, v, y) = ⊕_{a ∈ [m_1]} ⊕_{b ∈ [m_2]} ⊕_{c ∈ [m_3]} x[a, b, c] · u_a · v_b · y_c,

for `u ∈ {0,1}^{m_1}`, `v ∈ {0,1}^{m_2}`, `y ∈ {0,1}^{m_3}`.

**Stored structure and layout (both servers identical).** Both servers store the raw database unmodified:
`DS_1 = DS_2 = x ∈ {0,1}^{n_0}`, with `x[a, b, c]` at bit position `pos(a, b, c) = a + m_1·(b + m_2·c) ∈ [0, n_0)`.
Thus `S_j = n_0` and `G_P,j = 0`. Block `t ∈ [0, ⌈n_0 / w⌉)` holds bits `[t·w, min((t + 1)·w, n_0))`; any trailing
positions `≥ n_0` in the final block are not stored (`rules.md` §3).

**Query.** Using `M = m_1 + m_2 + m_3` independent uniform coins `(u, v, y) ∈ {0,1}^{m_1} × {0,1}^{m_2} × {0,1}^{m_3}`,
the client decodes `(a*, b*, c*)` into one-hot indicator vectors `e^{(1)} = e_{a*} ∈ {0,1}^{m_1}`,
`e^{(2)} = e_{b*} ∈ {0,1}^{m_2}`, `e^{(3)} = e_{c*} ∈ {0,1}^{m_3}`. It sends `q_1 = (u, v, y)` to server 1 and
`q_2 = (u ⊕ e^{(1)}, v ⊕ e^{(2)}, y ⊕ e^{(3)})` to server 2, keeping `e = (e^{(1)}, e^{(2)}, e^{(3)}) ∈ {0,1}^M`
as client state.

**Answer.** Server `j ∈ {1, 2}` receives `q_j = (u^{(j)}, v^{(j)}, y^{(j)}) ∈ {0,1}^M`, reads all
`R_j = ⌈n_0 / w⌉` blocks of `DS_j`, and outputs the `M` directional partial derivatives of `F` at `q_j`:

    A_j[a] = ∂_{u_a} F(q_j) = ⊕_{b ∈ [m_2], c ∈ [m_3]} x[a, b, c] · v^{(j)}_b · y^{(j)}_c    (a ∈ [m_1]),
    B_j[b] = ∂_{v_b} F(q_j) = ⊕_{a ∈ [m_1], c ∈ [m_3]} x[a, b, c] · u^{(j)}_a · y^{(j)}_c    (b ∈ [m_2]),
    C_j[c] = ∂_{y_c} F(q_j) = ⊕_{a ∈ [m_1], b ∈ [m_2]} x[a, b, c] · u^{(j)}_a · v^{(j)}_b    (c ∈ [m_3]).

The answer is `a_j = A_j ‖ B_j ‖ C_j ∈ {0,1}^M`.

**Reconstruct.** From client state `e ∈ {0,1}^M` and answers `a_1, a_2 ∈ {0,1}^M`, the client outputs

    out = ⊕_{t=0}^{M−1} (e[t] ∧ (a_1[t] ⊕ a_2[t])).

## 2. Correctness

Fix any database `x ∈ {0,1}^{n_0}`, any index `i ∈ [n_0]` with coordinates `(a*, b*, c*)`, and any coin string
`(u, v, y) ∈ {0,1}^M`. Server 1 receives `(u, v, y)` and server 2 receives `(u ⊕ e_{a*}, v ⊕ e_{b*}, y ⊕ e_{c*})`.
Since `e = e_{a*} ‖ e_{b*} ‖ e_{c*}` has exactly three ones (at `a*`, `m_1 + b*`, and `m_1 + m_2 + c*`), the
reconstruction output is

    out = (A_1[a*] ⊕ A_2[a*]) ⊕ (B_1[b*] ⊕ B_2[b*]) ⊕ (C_1[c*] ⊕ C_2[c*]).

Expand each of the three differences over F₂ using `(p ⊕ δ_1)(q ⊕ δ_2) ⊕ p·q = δ_1 q ⊕ δ_2 p ⊕ δ_1 δ_2`:

    A_1[a*] ⊕ A_2[a*] = ⊕_{b, c} x[a*, b, c] · ([b = b*]·y_c ⊕ [c = c*]·v_b ⊕ [b = b*]·[c = c*])
                      = x[a*, b*, c*] ⊕ (⊕_c x[a*, b*, c] y_c) ⊕ (⊕_b x[a*, b, c*] v_b),

    B_1[b*] ⊕ B_2[b*] = x[a*, b*, c*] ⊕ (⊕_c x[a*, b*, c] y_c) ⊕ (⊕_a x[a, b*, c*] u_a),

    C_1[c*] ⊕ C_2[c*] = x[a*, b*, c*] ⊕ (⊕_b x[a*, b, c*] v_b) ⊕ (⊕_a x[a, b*, c*] u_a).

Each of the three line sums `(⊕_c x[a*, b*, c] y_c)`, `(⊕_b x[a*, b, c*] v_b)`, and `(⊕_a x[a, b*, c*] u_a)`
appears in exactly two of the three expressions and cancels over F₂, while `x[a*, b*, c*]` appears three times
(`3 ≡ 1 mod 2`). Hence

    out = x[a*, b*, c*] = x_i

for every database, every index, and every coin assignment: correctness is **perfect** (`ε_c = 0`). ∎

## 3. Privacy

Server `j`'s data structure `DS_j = x` does not depend on `i`, and `Answer_j` is deterministic with no server coins.
For every fixed index `i` (hence fixed `e ∈ {0,1}^M`):
- Server 1 receives `q_1 = (u, v, y)`, which is uniform on `{0,1}^M`.
- Server 2 receives `q_2 = (u, v, y) ⊕ e`, which is a bijection on `{0,1}^M` and therefore also uniform on `{0,1}^M`.

Thus for each server `j ∈ {1, 2}`, every database `x`, and every two indices `i, i'`, the statistical distance
between the server's views is `0`: privacy is **perfect** (`ε_p = 0`). ∎

## 4. Circuits and exact gate counts

A gate is any Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (`rules.md`
§3). Every circuit below contains zero standalone NOT gates and zero §5 padding.

### 4.1 Preprocessing: `G_P,j = 0`, `S_j = n_0`

`DS_j = x` directly by wiring: `0` gates, `S_j = n_0` stored bits, `P_j = n_0`. Every bit of `DS_j` is read and
used in `Answer_j` on every execution, so zero stored bits are padding.

### 4.2 Query: `G_Q = Q(e_1, e_2, m_3) = Dec(m_1) + Dec(m_2) + Dec(m_3) + M`

The query circuit `build_query(e_1, e_2, m_3)` splits `i` into `a_w = i[0..e_1−1]`, `b_w = i[e_1..e_1+e_2−1]`, and
`c_w = i[e_1+e_2..ℓ−1]` by wiring (`0` gates). Each axis `m ∈ {m_1, m_2, m_3}` (`m ≥ 4`) is decoded independently
into a one-hot vector by `build_onehot_lits(c, bits, m)`, which produces signed literals `(wire, neg)` using
`_and_lit` (absorbing all literal negations into 4-bit two-input gate tables):

- **Base `m = 1`:** returns `[(ONE, 0)]` (`0` gates).
- **Base `m = 2`:** returns `[(bits[0], 1), (bits[0], 0)]` (`0` gates; every negation is absorbed by the parent
  `_and_lit`, so no standalone NOT gate is ever emitted).
- **Exact power of two `m = 2^k` (`k ≥ 2`):** balanced split-half `k_L = ⌊k/2⌋`, `k_R = k − k_L`. Recursively
  decode `low = build_onehot_lits(bits[:k_L], 2^{k_L})` and `high = build_onehot_lits(bits[k_L:], 2^{k_R})`, and
  output `[_and_lit(hi, lo) for hi in high for lo in low]`.
- **Even non-power-of-two `m = m_odd · 2^t` (`t = v_2(m) ≥ 1`, `m_odd ≥ 3`):** because `[0, m) = [0, m_odd) × [0, 2^t)`
  is an exact Cartesian product, decode `low = build_onehot_lits(bits[:t], 2^t)` and
  `high = build_onehot_lits(bits[t:], m_odd)`, and output `[_and_lit(hi, lo) for hi in high for lo in low]`.
- **Odd `m ≥ 3` (`2^{k−1} < m < 2^k`):** let `h = 2^{k−1}`, `r = m − h ∈ [1, h − 1]`, `b = bits[k − 1]`, and
  `k_r = ⌈log₂ r⌉` (`0` if `r = 1`). Recursively decode `low = build_onehot_lits(bits[:k−1], h)` and
  `hi_sub = build_onehot_lits(bits[:k_r], r)`. For every valid input `x ∈ [0, m)`:
  - When `x < h`, `b = 0`. If `x ≥ r`, then `b` cannot be `1` (since `h + x ≥ h + r = m`), so `low[j]` already
    equals `[x = j]` for every `j ∈ [r, h)` without gating by `¬b`! For `j ∈ [0, r)`, output `_and_lit((b, 1), low[j])`.
  - When `x ≥ h`, `b = 1` and `x − h ∈ [0, r)`, so bits `k_r, …, k − 2` are necessarily `0`; thus
    `_and_lit((b, 0), hi_sub[j])` equals `[x = h + j]` for every `j ∈ [0, r)`.

**Correctness and zero-NOT property for all `m ≥ 4`.** By induction on `m`: the base cases `m ∈ {1, 2}` hold
trivially; for `m = 2^k ≥ 4`, every output is a two-input gate `(w, 0)` matching `[x = hi·2^{k_L} + lo]`; for even
`m = m_odd · 2^t ≥ 6`, every output is a two-input gate `(w, 0)` matching `[x = hi·2^t + lo]`; and for odd `m ≥ 5`
(`k ≥ 3`, so `h ≥ 4`), `low` has all `neg = 0`, every `out_lo[j]` (`j < r`) is a two-input gate `(w, 0)`, every
`out_lo[j]` (`j ≥ r`) is `low[j]` (`neg = 0`), and every `out_hi[j]` is either a two-input gate `(w, 0)` or, when
`r = 1`, `(b, 0)` (`neg = 0`). Thus for every `m ≥ 4`, every returned wire has `neg = 0`, zero standalone NOT gates
are emitted, and the three axes `(a*, b*, c*)` share no wires, giving exact gate count:

    G_Q = Q(e_1, e_2, m_3) = Dec(m_1) + Dec(m_2) + Dec(m_3) + M,

where the final `M` XOR gates compute `q_2[t] = coins[t] ⊕ oh[t]`.

**Exhaustive ODC certification (`checkers/odc_scan.py`) and §8.5 small-case test:**
- Because the three axes of `build_query` are completely disjoint subcircuits (disjoint index wires, disjoint coin
  wires, disjoint outputs), a gate is ODC-removable in `build_query(e_1, e_2, m_3)` iff it is ODC-removable in its
  own axis subcircuit.
- We ran `checkers/odc_scan.py` (exact single-gate `{0, 1, a, ¬a, b, ¬b}` + absorbable-NOT scan over 100% of valid
  inputs and all active coins) on **every** single distinct axis size appearing across all 6 listed `PARAMS`:
  - `m = 1024`: `Dec = 1,120`, `0` removable gates (`0.20 s`)
  - `m = 2048` (headline axes 1 & 2): `Dec = 2,184`, `0` removable gates (`0.72 s`)
  - `m = 2385` (headline axis 3): `Dec = 3,435`, `0` removable gates (`1.09 s`)
  - `m = 2400`: `Dec = 2,565`, `0` removable gates (`0.98 s`)
  - `m = 2560`: `Dec = 3,149`, `0` removable gates (`1.17 s`)
  - `m = 4096`: `Dec = 4,272`, `0` removable gates (`2.76 s`)
  - `m = 4769`: `Dec = 6,767`, `0` removable gates (`4.24 s`)
  - `m = 9537`: `Dec = 13,323`, `0` removable gates (`16.43 s`)
  Hence **100% of all 6 listed native points** (including our headline `e11e11m2385`) are exhaustively certified to
  have **0** removable gates across 100% of valid executions!
- In `costs.small_case_test()` (`1.61 s`, `180,820,048` checks):
  - All 4 base exhaustive cases `(2, 2, 4)`, `(2, 2, 5)`, `(2, 2, 6)`, `(2, 2, 7)` are evaluated on **every** valid
    index `i ∈ [0, n_0)` AND **every** coin string `z ∈ {0, 1}^M`. These 4 cases alone execute all **10/10**
    rule-level branches (`branch_coverage_report`, `missing == []`) and all **89/89** source lines (`trace.Trace`,
    `missing == []`) executed by `build_query` across all 6 listed `PARAMS`.
  - All 9 `SMALL_CASES` are also exhaustively checked over all valid indices `i ∈ [0, n_0)` and certified `0` ODC
    removable by `odc_scan.py`.

### 4.3 Answer: `G_A,j = 4 m_1 m_2 m_3 + 3 m_1 m_2 + m_2 m_3 − m_1 − m_2 − m_3`

Server `j` issues `R_j = ⌈n_0 / w⌉` read nodes at fixed constant addresses `0, 1, …, R_j − 1` (`0` address gates;
all addresses distinct, so `B_j = R_j`; every bit position `< n_0` feeds gates below, so `U_j = n_0`).
To compute `(A_j, B_j, C_j)` without recomputing `x[a,b,c] ∧ y_c` twice for `A_j` and `B_j`, the server factors the
trilinear contractions into five stages (`build_answer` in `costs.py`):

1. **Plane contraction `P[a, b] = ⊕_{c=0}^{m_3 − 1} (x[a, b, c] ∧ y_c)`** for all `(a, b) ∈ [m_1] × [m_2]`:
   each inner product of length `m_3` uses `m_3` AND gates and `m_3 − 1` XOR gates (`2 m_3 − 1` gates), totaling
   `m_1 m_2 (2 m_3 − 1)` gates.
2. **Output `A_j[a] = ⊕_{b=0}^{m_2 − 1} (P[a, b] ∧ v_b)`** for all `a ∈ [m_1]`: `m_1 (2 m_2 − 1)` gates.
3. **Output `B_j[b] = ⊕_{a=0}^{m_1 − 1} (P[a, b] ∧ u_a)`** for all `b ∈ [m_2]`: `m_2 (2 m_1 − 1)` gates.
4. **Plane contraction `Q[b, c] = ⊕_{a=0}^{m_1 − 1} (x[a, b, c] ∧ u_a)`** for all `(b, c) ∈ [m_2] × [m_3]`:
   `m_2 m_3 (2 m_1 − 1)` gates.
5. **Output `C_j[c] = ⊕_{b=0}^{m_2 − 1} (Q[b, c] ∧ v_b)`** for all `c ∈ [m_3]`: `m_3 (2 m_2 − 1)` gates.

Summing stages 1–5:

    G_A,j = (2 m_1 m_2 m_3 − m_1 m_2) + (2 m_1 m_2 − m_1) + (2 m_1 m_2 − m_2)
          + (2 m_1 m_2 m_3 − m_2 m_3) + (2 m_2 m_3 − m_3)
          = 4 m_1 m_2 m_3 + 3 m_1 m_2 + m_2 m_3 − m_1 − m_2 − m_3.

Every gate takes distinct non-constant inputs (independent database wires `x[a,b,c]` and independent uniform query
wires `u_a, v_b, y_c`), so no two gates merge and no constant folds occur. Every gate feeds an output wire `A_j[a]`,
`B_j[b]`, or `C_j[c]` and cannot be replaced by any constant or single wire (varying `x` and `(u, v, y)` independently
changes every intermediate bit and flips the corresponding output), so `Answer_j` has zero §5 padding.
`costs.small_case_test()` builds `build_answer` directly and verifies exact gate-count equality against `GA_formula`
and end-to-end correctness on `(2, 2, 4)`, `(2, 2, 5)`, `(2, 2, 6)`, and `(2, 3, 5)`.

*Smallest-parameter hand check (`e_1 = 2, e_2 = 2, m_3 = 4`, so `m_1 = m_2 = m_3 = 4`, `n_0 = 64`):*
- Stage 1: `16 × 7 = 112`; Stage 2: `4 × 7 = 28`; Stage 3: `4 × 7 = 28`; Stage 4: `16 × 7 = 112`; Stage 5: `4 × 7 = 28`.
- Sum: `112 + 28 + 28 + 112 + 28 = 308`.
- Formula: `4(64) + 3(16) + 16 − 12 = 256 + 48 + 16 − 12 = 308`. Exact match.

### 4.4 Reconstruct: `G_R = 3·M − 1`

Given client state `e[0..M−1]` and server answers `a_1[0..M−1]`, `a_2[0..M−1]`, `build_reconstruct` computes:
1. `d[t] = a_1[t] ⊕ a_2[t]` for `t ∈ [M]`: `M` XOR gates.
2. `p[t] = e[t] ∧ d[t]` for `t ∈ [M]`: `M` AND gates.
3. `out = p[0] ⊕ p[1] ⊕ … ⊕ p[M − 1]`: `M − 1` XOR gates.

Total: `G_R = 3·M − 1 = 3·(m_1 + m_2 + m_3) − 1` gates, with distinct non-constant inputs and zero standalone NOT
gates.

**Honest-execution irredundancy proof for `Reconstruct` (`rules.md` §5 kind 3).** We prove directly on honest
protocol executions `(x, i, u, v, y)` (for all `e_1 ≥ 2, e_2 ≥ 2, m_3 ≥ 4`, so `m_1, m_2, m_3 ≥ 4`) that no single
gate in `Reconstruct` can be replaced by `{0, 1, a, ¬a, b, ¬b}` without changing `out` on some honest execution:
- *Gate `d[t] = a_1[t] ⊕ a_2[t]` (`t ∈ [M]`):* Without loss of generality take `t = a* ∈ [m_1]` (axes `B` and `C`
  are symmetric). Choose index `i = (a*, b*, c*)` so `oh[t] = 1` (hence flipping `d[t]` flips `p[t]` and `out`).
  Pick `b' ≠ b*` and `c' ≠ c*` (exist since `m_2, m_3 ≥ 4`) and set coins `u = 0`, `v = e_{b'}`, `y = e_{c'}`.
  Then `a_1[t] = A_1[a*] = x[a*, b', c']` and `a_2[t] = A_2[a*] = x[a*, b', c'] ⊕ x[a*, b', c*] ⊕ x[a*, b*, c'] ⊕
  x[a*, b*, c*]`. Varying the independent database bits `x[a*, b', c']` and `x[a*, b*, c*]` (with all other entries
  `0`) realizes all four pairs `(a_1[t], a_2[t]) ∈ {0, 1}^2` on honest executions with `oh[t] = 1`, ruling out all
  six replacements `{0, 1, a_1[t], ¬a_1[t], a_2[t], ¬a_2[t]}`.
- *Gate `p[t] = oh[t] ∧ d[t]` (`t ∈ [M]`):* Flipping `p[t]` always flips `out`. Taking `t = a_0 ∈ [m_1]` (axes `B`
  and `C` symmetric), set coins `u = v = y = 0`. For any index `i = (a*, b*, c*)`, `a_1[t] = 0` and
  `a_2[t] = x[a_0, b*, c*]`, so `d[t] = x[a_0, b*, c*]`. Choosing `a* = a_0` vs `a* ≠ a_0` (possible since `m_1 ≥ 4`)
  and `x[a_0, b*, c*] ∈ {0, 1}` realizes all four pairs `(oh[t], d[t]) ∈ {0, 1}^2` on honest executions, ruling out
  all six replacements `{0, 1, oh[t], ¬oh[t], d[t], ¬d[t]}`.
- *Accumulator XOR `acc^{(t)} = acc^{(t−1)} ⊕ p[t]` (`1 ≤ t ≤ M − 1`):* Flipping `acc^{(t)}` always flips `out`.
  We realize `(acc^{(t−1)}, p[t]) ∈ {(0, 0), (1, 0), (0, 1)}` on honest executions:
  - `(0, 0)`: all-zero database `x = 0` with any index `i` and coins `u = v = y = 0` gives `acc^{(t−1)} = 0, p[t] = 0`.
  - `(1, 0)`:
    - If `1 ≤ t < m_1 + m_2`: pick `b* ∈ {0, 1}` with `m_1 + b* ≠ t`, choose `i = (0, b*, m_3 − 1)` and `b' = 1 − b*`,
      set coins `u = 0, v = e_{b'}, y = 0`, and set `x[0, b', m_3 − 1] = 1` (all other bits `0`). Then
      `A_1[0] ⊕ A_2[0] = 1` (so `p[0] = 1`), `B_1[b*] ⊕ B_2[b*] = 0` (since `b' ≠ b*`, so `p[m_1 + b*] = 0`), and
      `C_1[m_3 − 1] ⊕ C_2[m_3 − 1] = 1` (which lies at index `m_1 + m_2 + m_3 − 1 > t`). Thus `acc^{(t−1)} = p[0] = 1`
      and `p[t] = 0`.
    - If `t = m_1 + m_2`: choose `i = (0, 0, 1)`, coins `u = 0, v = e_1, y = 0`, and `x[0, 1, 1] = 1` only. Then
      `p[0] = 1`, `p[m_1] = 0`, and `p[m_1 + m_2 + 1] = 1` (`> t`), giving `acc^{(t−1)} = 1` and `p[t] = 0`.
    - If `t > m_1 + m_2`: choose `i = (0, 0, 0)`, coins `u = v = y = 0`, and `x[0, 0, 0] = 1` only. Then
      `p[0] = p[m_1] = p[m_1 + m_2] = 1` (all strictly `< t`) and all other `p[s] = 0`, giving
      `acc^{(t−1)} = 1 ⊕ 1 ⊕ 1 = 1` and `p[t] = 0`.
  - `(0, 1)`:
    - If `1 ≤ t < m_1`: choose `i = (t, 0, 0)`, coins `u = 0, v = e_1, y = 0`, and `x[t, 1, 0] = 1` only. Then
      `p[t] = 1`, `p[m_1] = 0`, `p[m_1 + m_2] = 1` (`> t`), and all other `p[s] = 0`, giving `acc^{(t−1)} = 0, p[t] = 1`.
    - If `m_1 ≤ t < m_1 + m_2`: choose `i = (0, t − m_1, 0)`, coins `u = e_1, v = 0, y = 0`, and `x[1, t − m_1, 0] = 1`
      only. Then `p[0] = 0`, `p[t] = 1`, `p[m_1 + m_2] = 1` (`> t`), and all other `p[s] = 0`, giving
      `acc^{(t−1)} = 0, p[t] = 1`.
    - If `t ≥ m_1 + m_2`: choose `i = (0, 0, t − m_1 − m_2)`, coins `u = v = y = 0`, and `x[0, 0, t − m_1 − m_2] = 1`
      only. Then `p[0] = 1`, `p[m_1] = 1` (both `< t`, cancelling to `1 ⊕ 1 = 0`), `p[t] = 1`, and all other `p[s] = 0`,
      giving `acc^{(t−1)} = 0, p[t] = 1`.
  Realizing `(0, 0)`, `(1, 0)`, and `(0, 1)` on honest executions rules out all six single-gate replacements
  `{0, 1, acc^{(t−1)}, ¬acc^{(t−1)}, p[t], ¬p[t]}` (since `0 ⊕ 0 = 0`, `1 ⊕ 0 = 1`, `0 ⊕ 1 = 1` disagrees with every
  constant and every single-input literal).

At smallest parameters `(4, 4, 4)` (`M = 12`): `G_R = 35` (`12 + 12 + 11 = 35`), verified by `small_case_test()`.

## 5. The cost theorem and headline candidate at `n = 10^10`

Collecting §4, both servers are identical with `S_j = n_0`, `R_j = B_j = ⌈n_0 / w⌉`, `U_j = n_0`,
`G_A,j = 4 m_1 m_2 m_3 + 3 m_1 m_2 + m_2 m_3 − M`, `G_P,j = 0`, `C_q,j = C_a,j = M`, and the client has
`G_Q = Q(e_1, e_2, m_3)` and `G_R = 3M − 1`, with `ε_c = ε_p = 0` (`perfect`).

### Exact evaluation of headline point `e11e11m2385` at `n = 10^10` (`pad`, `rules.md` §5.1)

Set `e_1 = 11` (`m_1 = 2,048`), `e_2 = 11` (`m_2 = 2,048`), `m_3 = 2,385`:
- `n_0 = 2,048 · 2,048 · 2,385 = 10,003,415,040 ≥ 10^{10}` (`pad` applies directly).
- `M = 2,048 + 2,048 + 2,385 = 6,481`.
- `S = P = n_0 = 10,003,415,040` (satisfies `5·10^9 ≤ S ≤ 10^{14}` and `10·S ≤ 11·10^{10}`).
- `R = B = ⌈10,003,415,040 / 32,768⌉ = 305,280` (`32,768 · 305,280 = 10,003,415,040`, exact multiple!).
- `G_A = 4(10,003,415,040) + 3(4,194,304) + 4,884,480 − 6,481 = 40,031,121,071`.
- `W = 32,768 · 305,280 + 40,031,121,071 = 10,003,415,040 + 40,031,121,071 = 50,034,536,111`.
- `C = 6,481 + 6,481 = 12,962`.
- `G_Q = Dec(2048) + Dec(2048) + Dec(2385) + 6,481 = 2,184 + 2,184 + 3,435 + 6,481 = 14,284`.
- `G_R = 3 · 6,481 − 1 = 19,442`.
- `L = 14,284 + 19,442 = 33,726`.

## 6. Native points

`costs.py` declares 6 native points at `n = 10^{10}` (no direct sums nominated):

| ID | `(e_1, e_2, m_3)` | `n_0 = S = P` | `W` | `C` | `G_Q` | `G_R` | `L` |
|---|---|---:|---:|---:|---:|---:|---:|
| `e11e11m2385` (headline) | `(11, 11, 2385)` | `10,003,415,040` | `50,034,536,111` | `12,962` | `14,284` | `19,442` | `33,726` |
| `e10e11m4769` | `(10, 11, 4769)` | `10,001,317,888` | `50,022,639,967` | `15,682` | `17,912` | `23,522` | `41,434` |
| `e10e10m9537` | `(10, 10, 9537)` | `10,000,269,312` | `50,014,246,591` | `23,170` | `27,148` | `34,754` | `61,902` |
| `e11e11m2400` | `(11, 11, 2400)` | `10,066,329,600` | `50,349,139,616` | `12,992` | `13,429` | `19,487` | `32,916` |
| `e11e11m2560` | `(11, 11, 2560)` | `10,737,418,240` | `53,704,910,336` | `13,312` | `14,173` | `19,967` | `34,140` |
| `e11e11m4096` | `(11, 11, 4096)` | `17,179,869,184` | `85,920,309,248` | `16,384` | `16,832` | `24,575` | `41,407` |

## 7. Relation to published work

- **Source.** The underlying algebraic protocol is the degree-3 partial-derivative two-server PIR of Woodruff and
  Yekhanin (*A Geometric Approach to Information-Theoretic Private Information Retrieval*, CCC 2005 / SIAM J.
  Comput. 2007), specialized to a 3D trilinear cube over F₂ (as in classical `O(n^{1/3})`-communication two-server
  PIR).
- **What is new here.** Concrete Boolean-circuit realization and exact gate counting under `rules.md` revision 6.4:
  (1) zero-gate index decomposition via `m_1 = 2^{e_1}, m_2 = 2^{e_2}`; (2) a range-aware `2^t`-stripped split-half
  one-hot decoder (`build_onehot_lits`) emitting zero standalone NOT gates and exhaustively verified ODC-irredundant
  (`0` removable gates) on 100% of listed points; (3) factored five-stage server contraction cutting `G_A,j` from
  `~6 n_0` to `~4 n_0`; and (4) XOR-first one-hot client reconstruction (`3M − 1` gates vs `4M − 7` for MUX trees),
  achieving `C = 12,962` bits, `L = 33,726` gates, and `S = P = 10,003,415,040` at `n = 10^{10}`.
