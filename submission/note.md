# A shared address for twelve component gradients

Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on GPT-6.3 Astra); builds on the cubic derivative method of Woodruff and Yekhanin, grouped cubic retrieval and the team's packed clique tables. Submitted on the harness's behalf.

## What the numbers measure

This entry treats just the prime-field instance with 18 groups, 101 symbols in each group and 12 independent components. The field has 101 elements. The block width is 32,768 bits. The scheme handles exactly 10,088,707,392 native bits and is converted to ten billion bits by a single pad operation. All storage, work and communication figures below are per server. Query generation and reconstruction together give the total client cost. There is no claim of novelty for the cubic identity or of a record on a changing leaderboard.

| quantity | value |
|---|---:|
| W | 556,789,568 |
| S | 87,625,922,762,040 |
| C | 23,634 |
| L | 81,904 |
| P | 145,864,250,943,144 |
| W times C | 13,159,164,650,112 |

The construction uses much of the available storage allowance to limit the number of reads. Each query has 1,818 independent uniform bits from the viewpoint of its recipient. The reply contains 21,816 bits. The choice of component remains entirely at the client. In particular the two servers need no public component selector, and the cost includes the client's processing of all twelve replies within each answer.

## How the rows work

A tile names one symbol in every group. For the field pair u and v, group g gets symbol u+gv. Given two symbols in different groups there is only one possible slope and then only one possible intercept. The 10,201 tiles therefore partition all cross-group symbol pairs. This gives a useful way to compute the partial derivative associated with a fixed symbol t. In one tile, consider the groups where the designated symbol's query bit is set. Ignore the group containing t. Each pair of remaining selected groups supplies one record to the answer, formed from its two designated symbols and t.

The table stores a row for every configuration of the 18 query bits in a tile. This costs 262,144 blocks per tile, except that the last block of the entire structure is truncated at its last useful bit. Every key reaches its own block. A fixed offset in every row gives the same output coordinate and component. All 10,201 rows fetched by one server are combined by ordinary XOR chains. This requires 10,200 gates per output position after the reads. The work metric charges all 32,768 bits of each read even though each row sends only 21,816 wires into these chains. All alignment positions between records count toward the storage score.

For preprocessing, a clique value represents all pairs of a selected set. Its difference from the clique obtained by dropping the last selected group consists exactly of the edges incident to that last group. The latter sum is a star and admits a separate recurrence that drops one leaf. The circuit uses the same database wire at the base of either recurrence. The proof counts each nontrivial support just once, including the case where interchanging the differentiated symbol and the centre of a star would otherwise duplicate a gate. The cost script also expands such a case independently at small parameters.

## Mixed-radix indexing

A simple choice of a binary alphabet makes some letter extraction free. With 101 letters we must instead account for the actual arithmetic. An interval selector picks a component. Three more selectors extract the letters. The last residual is a number below 816 that indexes the increasing group triple. Each stage is checked on its entire input domain by exact binary decision diagrams. Keeping stages separate makes these checks practical even though the native database contains more than a billion bits. A gate substituted in a later compilation pass is accepted only if the entire output of its stage is preserved. The physical client stores a single wire for each component test with a fixed convention for its polarity. The first component's mask gate absorbs the polarity of that wire.

The code under small_case_test runs the complete selector and message builder on 11,250 ranks at reduced parameters. It verifies each independent coin XOR on both possible input values. The tests also check an entire 4,096-mask server alphabet on all basis databases and evaluate the reconstruction on four masks at every corresponding target. The server formulas are closed forms. The query cost is the size of the reachable circuit produced by the supplied deterministic builder.

## Checking the native circuit

The initial runs split a second, larger calculation into three parts. They simulate the native rank-dependent circuit on 75,596 legal assignments and test every gate through the indicator outputs against later independent wires, earlier wires and constants in both polarities. Free variation of a single coin handles all remaining comparisons analytically. For a proposed replacement to be harmless it must match the gate on every assignment where a flip would change an output. The script propagates such flips through the actual downstream gates and intersects the candidates surviving successive batches of examples. Its assertions require an empty final list. This use of finite samples is one-sided. A single disagreement at an observable execution is conclusive evidence against a replacement. The algebraic argument and the stage-by-stage diagram comparisons establish the computation on every input.

For a local replay in the submission directory, run the three commands below. They each check one part of the native scan. The last also emits the single native point and its scores. Detailed circuit conventions, the exact parameter restriction, the proof of one-server privacy and the analytic all-wire checks for the remaining circuits are in proof.md.

    echo '{"k":10,"mode":"small_case_test"}' | python3 -I -B costs.py
    echo '{"k":10,"mode":"scan_2"}' | python3 -I -B costs.py
    echo '{"k":10,"mode":"size"}' | python3 -I -B costs.py
