# Triangle, split and parity-4 two-server PIR with two-level one-hot client selection

Rules revision 6.4. All quantities are exact integers. The theorems are stated for the rules' block size
$w = 32768 = 2^\beta$, $\beta = 15$ (rules §3). The circuit builders in costs.py take $\beta$ as a parameter only so
that the small-case tests can run the same code at $\beta \le 6$; those cases lie outside the theorems' range, which
rules §8 item 5 allows. Every gate count below is a closed form (the only non-elementary term is the reference
divider count $D$, itself a closed form, rules §5).

Notation: $[P]$ is 1 if $P$ holds and 0 otherwise. Indices are 0-based. $X[a, b)$ is the substring of positions
$a, \dots, b-1$. $\ell = \max(1, \lceil \log_2 n_0 \rceil)$ is the index width (`index_width`). For a $b$-bit one-hot
decoder define

$$\mathrm{Dec}(1) = 0, \qquad \mathrm{Dec}(b) = 2^b + \mathrm{Dec}(\lceil b/2\rceil) + \mathrm{Dec}(\lfloor b/2\rfloor)\ (b \ge 2),$$

so $\mathrm{Dec}(15) = 32768 + \mathrm{Dec}(8) + \mathrm{Dec}(7) = 32768 + 288 + 180 = 33236$.
$D(n, m)$ denotes the reference divider count of rules §5 (`divmod_constant`, checker 6.3-fix9), whose closed form is
restated in costs.py as `D_ref` and checked there against the built circuit.

## 0. Theorem

**Theorem A (tri-kp).** Let $w = 32768$ ($\beta = 15$), integers $T \ge 1$, $0 \le R \le w/2$, and an even
integer $k \ge 128$. Put $n_0 = 3wT + 2R$, $\tau = [R \ge 1]$, $J = T + \tau$. The scheme of §1–§4 (Family A)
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

**Theorem B (split-kp).** Let $w = 32768$ ($\beta = 15$) and an integer $R \ge w$. Put $n_0 = 2R$ and
$G = \lceil n_0 / w \rceil$. The scheme of §5 (Family B) serves databases of $n_0$ bits with perfect correctness
and perfect privacy, with, for $j = 1, 2$: $S_j = U_j = C_{a,j} = R$, $R_j = B_j = \lceil R / w \rceil$,
$G_{A,j} = G_{P,j} = C_{q,j} = 0$, and

$$G_Q = 0, \qquad G_R = \mathrm{Dec}(\beta) + 2 n_0 + 2G - 3.$$

**Theorem C (par4-kp).** Let $w = 32768$ ($\beta = 15$) and an integer $M \ge 1$. Put $H = Mw$ and $n_0 = 8H$.
The scheme of §5C (Family C) serves databases of $n_0$ bits with perfect correctness and perfect privacy, with, for
$j = 1, 2$: $S_j = 15Mw$, $R_j = B_j = 2M$, $U_j = C_{a,j} = 2Mw$, $G_{A,j} = 5$, $G_{P,j} = 13Mw$, $C_{q,j} = 6$, and

$$G_Q = D(n_0, Mw) + 15, \qquad G_R = \mathrm{Dec}(\beta) + 8Mw + 3(2M - 1) + 4.$$

**Listed native points** (all used by plain padding to $n = 10^{10}$; the first two have $n_0 = n$):

| id | parameters | W | S | C | L | P |
|---|---|---|---|---|---|---|
| `triKP_T101725_R12800_k128` | A: $T = 101725$, $R = 12800$, $k = 128$ | 3,333,357,568 | 9,999,987,200 | 3,333,337,602 | 13,333,689,417 | 19,999,961,600 |
| `splitKP_R5000000000` | B: $R = 5\cdot 10^9$ | 5,000,003,584 | 5,000,000,000 | 5,000,000,000 | 20,000,643,585 | 5,000,000,000 |
| `par4KP_M38147` | C: $M = 38147$ | 2,500,001,797 | 18,750,013,440 | 2,500,001,798 | 10,000,269,486 | 35,000,025,088 |

For the first: $3\cdot 32768\cdot 101725 + 2\cdot 12800 = 10^{10}$; $D(10^{10}, 98304) = 88$ ($m_{odd} = 3$, $d = 2$,
$\ell = 34$, $\ell' = 19$, $s = 18$, $w_{diff} = 0$, $\sigma = 0$: $3 + 17\cdot 5 = 88$), so
$G_Q = 88 + 512 + 7 = 607$; $G_R = 33236 + 4\cdot 32768\cdot 101725 + 51199 + 3\cdot 101725 = 13{,}333{,}688{,}810$;
$L = 13{,}333{,}689{,}417$; $W = 32768\cdot 101726 = 3{,}333{,}357{,}568$; $C = 2 + 3{,}333{,}337{,}600$;
$P = S_1 + G_{P,1} = 9{,}999{,}987{,}200 + 9{,}999{,}974{,}400$.
For the second: $G = 305176$ (since $10^{10}/32768 = 305175.78$), $G_R = 33236 + 2\cdot 10^{10} + 610352 - 3$;
$R_j = \lceil 5\cdot10^9/32768\rceil = 152588$, $W = 32768\cdot 152588 = 5{,}000{,}003{,}584$.
For the third: $n_0 = 8\cdot 38147\cdot 32768 = 10{,}000{,}007{,}168 \ge n$; $D(n_0, 38147\cdot 2^{15}) = 184$
(computed by `D_ref` and by the built divider), so $G_Q = 199$; $G_R = 33236 + 8\cdot 38147\cdot 32768 + 3\cdot 76293 + 4
= 10{,}000{,}269{,}287$; $W = 32768\cdot 76294 + 5 = 2{,}500{,}001{,}797$; $C = 2Mw + 6 = 2{,}500{,}001{,}798$; $S = 15Mw = 18{,}750{,}013{,}440 \le 2n$; $P = 28Mw = 35{,}000{,}025{,}088$.

## 1. Family A: data structures and preprocessing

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

Positions at or beyond $S_j$ in block $3T$ are not stored (they read as zeros, rules §3).

## 2. Family A: query (client)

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

## 3. Family A: answers

Server $j$ receives the trit $q_j \in \{0,1,2\}$ (2 wires). For every row $m < T$ it has one read node with offset
$q_j$ (two wires, unsigned) and constant base $3m$, reading block $3m + q_j \le 3T - 1$; if $R \ge 1$ it has one read
node at the constant address $3T$. No address arithmetic: $G_{A,j} = 0$. All addresses lie in
$[0, \lceil S_j/w\rceil)$ because $q_j \le 2$ on every execution. The answer is the concatenation of the $T$ blocks
read ($w$ bits each) followed by the first $R$ bits of block $3T$: $C_{a,j} = wT + R$, $R_j = B_j = T + \tau$ (one
read node per block; no two read nodes ever address the same block, since their bases differ by multiples of 3 and
offsets are $< 3$). Every wire of every read node is sent, so $U_j = wT + R$ (positions $\ge R$ of block $3T$ are not
stored).

## 4. Family A: reconstruction (two-level one-hot selection)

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

### 4.1 Correctness of Family A (perfect)

Fix $x$, $i < n_0$ and the coins. *Tail index* ($i \ge 3wT$): $p = i - 3wT < 2R \le w$ and, since $w \mid 3wT$,
$i \bmod w = p$; $\lfloor i/3w\rfloor = T$, so the multiplexer returns $t[T] = \theta[p]$, which is
$x[3wT + p]$ by §1 and §3 (server 1 sends tail positions $[0,R)$, server 2 sends $[R, 2R)$ of the tail).
*Row index*: $i = 3wm + aw + c$ with $m < T$, $a \in \{0,1,2\}$, $c < w$. The multiplexer selects $t[m]$ and
$h$ selects column $c$, so $y = A_2[m][c] \oplus (\mathit{use} \wedge A_1[m][c])$. Server 2 sent
$X_{3m + q_2}$ and server 1 sent $P_{m, q_1}$ with $q_2 = a + r$, $q_1 = a - r$ (mod 3).
If $r = 0$: $\mathit{use} = 0$, $q_2 = a$, and $y = X_{3m+a}[c] = x_i$.
If $r \ne 0$: $\mathit{use} = 1$ and $P_{m, a - r} = X_{3m + (a - r + 1)} \oplus X_{3m + (a - r + 2)}$ (parts mod 3).
For $r = 1$ this is $X_{3m+a} \oplus X_{3m+a+1}$; for $r = 2$ it is $X_{3m+a-1} \oplus X_{3m+a} = X_{3m+a+2}
\oplus X_{3m+a}$. In both cases $P_{m,a-r} = X_{3m+a} \oplus X_{3m+(a+r)}$, so
$y = X_{3m+a+r}[c] \oplus X_{3m+a}[c] \oplus X_{3m+a+r}[c] = x_i$. Hence $\varepsilon_c = 0$.

### 4.2 Privacy of Family A ($\varepsilon_p = 2^{-k}$ exactly)

The integer $Z = \sum_u z_u 2^u$ is uniform on $[0, 2^k)$. With $k$ even, $2^k \equiv 1 \pmod 3$; write
$Q = (2^k - 1)/3$. Then $\Pr[r = 0] = (Q+1)/2^k$ and $\Pr[r = 1] = \Pr[r = 2] = Q/2^k$. Server 1's view is
determined by $q_1 = (a - r) \bmod 3$ (rules §7: its structure and coins do not depend on $i$), and server 2's by
$q_2 = (a + r) \bmod 3$. For index $i$ with part $a$, $q_j$ has the distribution of $r$ shifted by $\pm a$: it puts
mass $(Q+1)/2^k$ on $a$ and $Q/2^k$ on each other trit. For two indices with parts $a \ne a'$ the statistical
distance is $\tfrac12(1/2^k + 1/2^k) = 2^{-k}$, and it is 0 when $a = a'$. The row, column and tail position are not
sent. Hence $\varepsilon_p = 2^{-k}$ exactly for each server; the declaration is `kp = k` ($k \ge 128$). The test
`small_case_test` part (d) checks the distribution of $r$ exactly for $k = 2, \dots, 10$ through the same builder.

## 5. Family B (split-kp)

Server 1 stores $x[0, R)$ and server 2 stores $x[R, 2R)$ (no preprocessing gates). There is no query
($C_{q,j} = 0$, $G_Q = 0$). Each server reads its $\lceil R/w\rceil$ blocks at constant addresses (distinct) and
sends its whole structure: $C_{a,j} = U_j = R$, $R_j = B_j = \lceil R/w\rceil$, $G_{A,j} = 0$. The client has
$\theta = A_1 \| A_2 = x$ and computes $h$ as in §4 step 1 ($\mathrm{Dec}(\beta)$ gates), then for each group
$g < G$ the bit $t[g] = \bigoplus_{c:\ gw + c < n_0} (h[c] \wedge \theta[gw + c])$ ($2\,|g| - 1$ gates for a group of
$|g|$ bits; the groups partition $[0, n_0)$, giving $2n_0 - G$ gates), and outputs `build_mux_tree`$((t[g])_g,
i_\beta, \dots, i_{\beta + \lceil\log_2 G\rceil - 1})$ ($3(G - 1)$ gates). Since $i \bmod w$ and $\lfloor i / w\rfloor$
are the low $\beta$ and the remaining index bits, $y = \theta[i] = x_i$: perfect correctness. The servers receive
nothing, so privacy is perfect. $G_R = \mathrm{Dec}(\beta) + 2n_0 - G + 3(G - 1) = \mathrm{Dec}(\beta) + 2n_0 + 2G - 3$.
$R \ge w$ ensures $G \ge 2$ and $\ell \ge \beta + 1$.

## 5C. Family C (par4-kp): parity-split subset XOR with interleaved rows

Parameters $M \ge 1$; $w = 2^\beta$ ($\beta = 15$ in the theorem), $H = Mw$ (the length of one part), $n_0 = 8H$.

**Database layout.** For half $h \in \{0,1\}$ and part $s \in \{0,1,2,3\}$ let $P_{h,s} = x[H(h + 2s), H(h+2s) + H)$;
row $\rho < M$ of a part is its $w$-bit substring $P_{h,s}[\rho] = P_{h,s}[\rho w, (\rho+1)w)$. Index
$i = \mathit{off} + H(h + 2\,\mathit{blk})$ with $\mathit{off} < H$, $\mathit{blk} < 4$; $\rho = \lfloor
\mathit{off}/w\rfloor$, and the column is $c = \mathit{off} \bmod w = i \bmod w$ (as $w \mid H$).

**Encodings.** For $u \in \{0,1\}^3$ (as an integer $< 8$): $\mathrm{odd}(u) = (u_0, u_1, u_2, 1 \oplus u_0 \oplus u_1
\oplus u_2)$ and $\mathrm{even}(u) = (u_0, u_1, u_2, u_0 \oplus u_1 \oplus u_2)$, subsets of the four parts;
$\mathrm{flip}(\mathit{blk}) = e_{\mathit{blk}}$ for $\mathit{blk} < 3$ and $0$ for $\mathit{blk} = 3$. Then, for every
$u$ and $\mathit{blk}$: $\mathrm{even}(u) \oplus \mathrm{odd}(u \oplus \mathrm{flip}(\mathit{blk})) = e_{\mathit{blk}}$
(4 parts) — for $\mathit{blk} < 3$ the first three coordinates give $e_{\mathit{blk}}$ and the parity coordinates agree;
for $\mathit{blk} = 3$ the first three agree and the parity coordinates differ. For a subset $\sigma$ write
$\Sigma_h(\sigma)[\rho] = \bigoplus_{s \in \sigma} P_{h,s}[\rho]$.

**Data structures** ($S_j = 15Mw$). Slots of region 1: $\mathit{slot}(0) = 7$ and $\mathit{slot}(r) = r$ for
$1 \le r \le 6$.
* Server 1: block $8t + v$ ($t < M$, $v < 8$) holds $\Sigma_1(\mathrm{odd}(v))[t]$ (region 0); block $8M + 7t + r$
  ($r < 7$) holds $\Sigma_0(\mathrm{even}(\mathit{slot}(r)))[t]$ (region 1).
* Server 2: the mirror, with halves exchanged: block $8t + v$ holds $\Sigma_0(\mathrm{odd}(v))[t]$ and block
  $8M + 7t + r$ holds $\Sigma_1(\mathrm{even}(\mathit{slot}(r)))[t]$.

**Preprocessing** ($G_{P,j} = 13Mw$): for each of the $Mw$ row positions, with $a_0..a_3$ the bits of the half stored
in odd form and $b_0..b_3$ those of the other half: odd subsets $a_0, a_1, a_2, a_3$ (copies), $p = a_0 \oplus a_1$,
$p' = a_2 \oplus a_3$, $p \oplus a_2, p \oplus a_3, p' \oplus a_0, p' \oplus a_1$ (6 gates, masks 7, 11, 13, 14);
even subsets: the six pairs $b_s \oplus b_t$ and $(b_0 \oplus b_1) \oplus (b_2 \oplus b_3)$ (7 gates). The gadget is
checked exhaustively by `_preprocess_gates_C`.

**Query** (`build_query_C`, $G_Q = D(n_0, Mw) + 15$, $C_{q,j} = 6$). $(\mathit{qd}, \mathit{rd}) \leftarrow$
`divmod_constant`$(i, Mw)$ (reference divider, verbatim); $h = \mathit{qd}_0$, $\mathit{blk} = \mathit{qd}_1 +
2\mathit{qd}_2$; the row bits are $\mathit{rd}_\beta, \dots$ ($\lceil\log_2 M\rceil$ wires). Coins $u, v \in
\{0,1\}^3$. $e_0 = \neg\mathit{qd}_1 \wedge \neg\mathit{qd}_2$, $e_1 = \mathit{qd}_1 \wedge \neg\mathit{qd}_2$,
$e_2 = \neg\mathit{qd}_1 \wedge \mathit{qd}_2$ (3 gates; $e = \mathrm{flip}(\mathit{blk})$), $x^0_t = \neg h \wedge e_t$,
$x^1_t = h \wedge e_t$ (6 gates), $q_{2,H0} = u \oplus x^0$, $q_{2,H1} = v \oplus x^1$ (6 gates). Server 1 receives
$q_1 = (u, v)$ (wiring), server 2 receives $q_2 = (q_{2,H0}, q_{2,H1})$. As for Family A, every gate of the divider
instance reaches a used output: writing $M = 2^e M'$ with $M'$ odd, the divider strips $\beta + e$ low bits and
divides by $M'$ (no gates if $M' = 1$); its $d = \lceil\log_2 M'\rceil$ remainder bits are the row bits
$\mathit{rd}_{\beta+e}, \dots$, all used because $\lceil\log_2 M\rceil = e + d$, and every carry, comparison and
remainder gate feeds the final remainder. The 15 other query gates have non-constant, pairwise distinct input pairs.

**Answers** ($G_{A,j} = 5$, $R_j = B_j = 2M$, $U_j = C_{a,j} = 2Mw$). The clamp maps a 3-bit $u$ to
$r = 0$ if $u = 7$ and $r = u$ otherwise: $\mathit{all1} = (u_0 \wedge u_1) \wedge u_2$, $r_t = u_t \wedge \neg
\mathit{all1}$ (5 gates, checked by `_server_answer_gates_C`); $r \le 6$ always. Server 1, for every row $t < M$:
a read node with offset $\mathrm{clamp}(u)$ and base $8M + 7t$, and one with offset $v$ and base $8t$. Its answer is
the region-1 blocks for rows $0..M-1$ (the "H0 part", $Mw$ bits) followed by the region-0 blocks (the "H1 part").
Server 2: offset $q_{2,H0}$ with base $8t$ (its H0 part) and offset $\mathrm{clamp}(q_{2,H1})$ with base $8M + 7t$
(its H1 part). All addresses are in range and the $2M$ read nodes of a server always address distinct blocks
(different rows or different regions). Every read wire is sent.

**Reconstruction** (`build_client_C`; $G_R = \mathrm{Dec}(\beta) + 8Mw + 3(2M-1) + 4$). $h$-decoder of $i \bmod w$
as in §4 ($\mathrm{Dec}(\beta)$); $\mathit{nz}_1 = (u_0 \vee u_1) \vee u_2$ and $\mathit{nz}_2$ likewise on
$q_{2,H1}$ (4 gates). For each row $\rho < M$ and half $h$: $s_{j,h}[\rho] = \bigoplus_{c<w} (\mathrm{h}[c] \wedge
A_j[h][\rho][c])$ ($2w - 1$ gates each, four per row), $t[2\rho] = s_{2,0}[\rho] \oplus (\mathit{nz}_1 \wedge
s_{1,0}[\rho])$ and $t[2\rho+1] = s_{1,1}[\rho] \oplus (\mathit{nz}_2 \wedge s_{2,1}[\rho])$ (4 gates per row): $8w$
gates per row. Output $y = $ `build_mux_tree`$((t[0..2M-1]), (h, \mathit{rd}_\beta, \dots))$: $3(2M - 1)$ gates.

**Correctness (perfect).** Fix $x$, $i = (\mathit{off}, h, \mathit{blk})$ and coins; $y = t[2\rho + h]$ evaluated at
column $c$. *Half 0:* $A_2[0][\rho] = \Sigma_0(\mathrm{odd}(u \oplus \mathrm{flip}(\mathit{blk})))[\rho]$. If $u \ne 0$,
$\mathit{nz}_1 = 1$ and $A_1[0][\rho]$ is the slot $\mathrm{clamp}(u)$, which holds $\Sigma_0(\mathrm{even}(u))[\rho]$
($u = 7$ is in slot 0, $u \in 1..6$ in slot $u$); if $u = 0$, $\mathit{nz}_1 = 0$ and $\Sigma_0(\mathrm{even}(0)) = 0$.
Either way $y = \Sigma_0(\mathrm{odd}(u \oplus \mathrm{flip}) \oplus \mathrm{even}(u))[\rho][c] = P_{0,\mathit{blk}}[\rho][c]
= x_i$. *Half 1:* $A_1[1][\rho] = \Sigma_1(\mathrm{odd}(v))[\rho]$ and, when $q_{2,H1} = v \oplus \mathrm{flip} \ne 0$,
$A_2[1][\rho] = \Sigma_1(\mathrm{even}(q_{2,H1}))[\rho]$ (else masked, and $\mathrm{even}(0) = \emptyset$), so
$y = \Sigma_1(\mathrm{odd}(v) \oplus \mathrm{even}(v \oplus \mathrm{flip}))[\rho][c] = x_i$ by the identity above with
$u = v \oplus \mathrm{flip}$.

**Privacy (perfect).** $q_1 = (u, v)$ is uniform; $q_2 = (u, v) \oplus (\neg h\, \mathrm{flip}(\mathit{blk}),\ h\,
\mathrm{flip}(\mathit{blk}))$ is a fixed translate of a uniform string, hence uniform, for every index.

**Relation.** This is the parity-split subset-XOR scheme of the parity-xor submission on this track (power-of-two
block sizes, mux-tree reconstruction), here with rows interleaved block-wise (so arbitrary $M$ needs only the
reference divider in the query and no address arithmetic beyond the 5-gate clamp) and with the two-level one-hot
reconstruction: $L \approx n_0$ instead of $1.5\,n_0$.

## 6. No padding (rules §5)

1. *Stored bits.* Every stored bit is read on some execution (Family A: server $j$ reads one block of every row;
   which one varies with $q_j$, and over executions every block $3m + v$ is read, since $q_j$ takes every value;
   Family B: everything is read; Family C: block $8t + v$ is read whenever the corresponding offset equals $v$, and
   region-1 slot $r$ whenever the clamped offset is $r$, with its bits unmasked when the raw offset is non-zero). Every read wire is sent and feeds an AND gate with a decoder literal, so it is used
   (it decides the output when $i$ points at it). No headers, no copies, no junk: block $3T$ stores exactly $R$ bits.
2. *Message bits.* Each answer bit determines the output on some execution (the one whose index selects it, with
   $r \ne 0$ for server-1 row bits), so none is ignored; no answer bit equals another bit of the same message on every
   execution (over all databases they are distinct database bits, distinct pair XORs or distinct subset XORs). The
   query bits are pairwise not equal on every execution and all matter (Family C: each of the six bits selects among
   distinct subsets).
3. *Removable gates.* Every one-hot output $h[c]$ is used (each row has an AND for every $c < w$, $T \ge 1$). Replacing
   any selection AND by a constant, its input or its negation changes the output when $i$ selects that position (for
   a suitable database); every chain XOR merges disjoint, individually observable sets of terms; $\mathit{use}$ and the
   $t[m]$ gates are needed by §4.1 ($r = 0$ versus $r \ne 0$); the coin tree and `add3` gates are needed for exact
   $q_j$ values. `divmod_constant` and `build_mux_tree` are the reference circuits $D$ and $M$, verbatim (charged at
   exactly $D(n_0, 3w)$ and $M(J, 1)$). Beyond this argument, `small_case_test` runs the exact single-gate
   output-level ODC scan of rules §5 (replacement by $0, 1, a, \neg a, b, \neg b$, plus absorbable-NOT detection),
   comparing all client outputs (both queries and the reconstructed bit) over **all** valid executions (every
   database, every index, every coin string; for Family C every database of the affine spanning set of §7), on 8
   Family A, 6 Family B and 9 Family C small cases (one of them over all $2^{16}$ databases), and finds nothing. The
   same executions are also used for the reviewer standard of rules §5 kind 3: `wire_identity_scan` checks that no
   counted gate is identically equal, on all those executions, to a constant or to any existing wire that is not one
   of its descendants, or to its negation; it finds nothing. The Family C answer clamp (5 gates) and
   preprocessing gadget (13 gates per position) are irredundant: each clamp gate is needed to map $u = 7$ to slot 0
   and keep $u \in 1..6$, and each preprocessing gate produces a distinct stored subset. In those
   scans only the reference divider is exempt; the multiplexer trees (also a reference circuit) are scanned and are
   clean.
4. *Duplicate reads.* None (§3: distinct bases mod 3 per row; constant reads at distinct blocks; Family C: distinct
   rows or regions).
5. *Error-only subcircuits.* None: the only randomness is $r$ (Family A) or $(u, v)$ (Family C), which is what makes
   the queries private; correctness is perfect.

## 7. Cost script and small-case tests (rules §8 item 5)

`costs.py` (standard library) builds every client circuit with a gate builder identical to the reference one
(`Circuit`, constant folding and merging included). `native_points()` evaluates the theorem's closed forms
(`point_A`, `point_B`, `point_C`, `GQ_A`, `GR_A`, `GR_B`, `GQ_C`, `GR_C`, `dec_count`, `D_ref`).
`small_case_test()`:

* (a) builds `build_client_A` for 210 parameter sets and `build_client_B` for 24, and asserts the built query and
  reconstruction gate counts equal $G_Q$ and $G_R$ of §0 (and that the built divider equals `D_ref`); it also builds
  the listed point's query circuit at full size and checks $G_Q = 607$; likewise `build_client_C` for 48 parameter
  sets ($\beta = 1..6$, $M \in \{1,2,3,4,5,7,12,13\}$) and the listed Family C query circuit at full size
  ($G_Q = 199$); and the Family C clamp and preprocessing gadgets exhaustively;
* (b) end-to-end: for 8 Family A cases ($(T, R, k, \beta) \in \{(1,0,2,1), (1,1,2,1), (2,0,2,1), (2,1,2,1),
  (1,1,4,1), (1,0,6,1), (1,1,2,2), (1,2,2,2)\}$) and 6 Family B cases ($(R, \beta) \in \{(2,1), (3,1), (4,2), (5,2),
  (8,3), (9,3)\}$) it evaluates the built client circuit on every database $x \in \{0,1\}^{n_0}$, every index
  $i < n_0$ and every coin string, with the servers' answers computed directly from the stored structures of §1 and
  §5 (not from the client circuit), and asserts both the query wires (against $(a \mp r) \bmod 3$ computed
  directly) and the output (against $x_i$);
  For Family C, the case $(M, \beta) = (1, 1)$ ($n_0 = 16$) is run over **all** $2^{16}$ databases, every index and
  every coin string (about $6.7\cdot 10^7$ executions), processed in 8 chunks of two indices to bound memory (the
  circuit and its node ids are the same in every chunk; a scan finding must hold on every execution, so the findings
  are intersected over the chunks, and identity findings carry their polarity and constant value). For 8 further cases
  ($(M, \beta) \in \{(1,1), (2,1), (3,1), (5,1), (6,1), (1,2), (3,2), (1,3)\}$, covering $M$ odd, even, a power of
  two and not, and the divider's branches used at $M = 38147$) the databases range over the affine spanning set
  $\{0, e_0, \dots, e_{n_0 - 1}\}$. This is equivalent to all $2^{n_0}$ databases: for fixed index and coins, every
  answer bit is an XOR of database bits, and every client gate is either independent of $x$ (decoder, divider, query
  and mask gates, whose inputs are index and coin wires only), an XOR, or an AND whose one input is independent of
  $x$ (the selection ANDs, the masks $\mathit{nz} \wedge s$ and the multiplexer ANDs $\mathit{sel} \wedge (a \oplus b)$);
  no gate has two $x$-dependent inputs other than XORs. Hence every wire is an affine function of $x$ over
  $\mathbb F_2$. A single-gate replacement by $0, 1, a, \neg a, b, \neg b$ keeps this: an $x$-independent gate is
  replaced by an $x$-independent value (its inputs are $x$-independent), an $x$-dependent gate by a constant or an
  affine wire, and the structure of all other gates is unchanged. Two affine functions that agree on $0$ and on every
  $e_p$ agree everywhere, so the set decides both correctness and the scans exactly;
* (c) runs the ODC scan of §6 item 3 on those executions;
* (d) checks the exact distribution of $r$ for $k = 2..10$.

The cases cover every branch the listed points use: decoder base case and recursion (odd and even splits), $R = 0$
and $R \ge 1$, multiplexer trees with $J = 1$, even and odd $J$ (carried element), coin trees with one, two and three
leaves (odd carried element), the divider on restricted ranges and with $M$ odd, even and a power of two, and
multiplexer trees over $2M$ groups. The whole test takes about 9 s and about 110 MB of memory.

## 8. Relation to published constructions; what is new

The triangle scheme (server 1 stores pair XORs of a 3-part row, server 2 the raw parts, query trit shifts
$a \pm r$) is the $K_3$ instance of the classic two-server information-theoretic PIR from covering designs /
"storage-efficient" XOR schemes, as also used in the earlier tri-xor submission on this track (which proved the same
server costs and $L = 5n/3$ through conversions charging the reference multiplexer at 3 gates per bit). The split
scheme is the trivial two-server download. Selecting one bit out of $N$ by a two-level decomposition (a shared
one-hot decoder of the low index bits, one AND–XOR inner product per group, and a small selector over groups) is the
standard Klein–Paterson-style multiplexer construction, of size $2N + O(\sqrt N)$.

**What is new here** (the comparisons in this paragraph are non-normative context: they refer to earlier points on
this track and are not part of the theorem) is proving these schemes as single native points with this reconstruction circuit: one shared
one-hot decoder of the in-block offset serves every row of both answers, so the client pays about 2 gates per
received bit instead of 3 for multiplexer trees. Against the best known points with the same server costs this
lowers $L$ by 20% for the triangle point ($16{,}666{,}701{,}848 \to 13{,}333{,}689{,}417$, with $W, S, C, P$
unchanged) and by 33% for the split point ($29{,}999{,}999{,}997 \to 20{,}000{,}643{,}585$, with $S, C, P$
unchanged and $W = 5{,}000{,}003{,}584$), and by 33% for the parity-4 point ($15{,}000{,}797{,}224 \to
10{,}000{,}269{,}486$, with $W, S, C, P$ also slightly lower than the earlier parity-xor direct sum, because one
native point with arbitrary $M$ covers $n$ with less slack). The query of Family A uses a 6-gate mod-3 adder, so the coin-to-trit reduction costs
$4k - 6$ gates.
