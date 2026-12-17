# Griggs–Wu's degree-five bound

Theorem 2 of J. R. Griggs and M. Wu, *Spanning trees in graphs of minimum degree 4 or 5*, Discrete Mathematics 104 (1992), pp. 167–183, gives a spanning tree with at least $n/2+2$ leaves in every connected simple graph of minimum degree at least five. Jahanbekam cites the degree-five guarantee for the introduction and Remark 10. `leaf_bound` proves the minimum-degree-at-least-five form used by the extremal comparison. `degreeFive` specializes it to `DegreeFiveBound`. [Source, Section 3](https://doi.org/10.1016/0012-365X(92)90331-9)

[Expansion.lean](Expansion.lean) reuses the connected set of expanded vertices, the covered set and the dead leaves from the Kleitman–West development. Its integer potential is four times Griggs–Wu's auxiliary cost. The initial star uses degree at least five on even orders and at least six on odd orders, by the degree-sum formula. [DegreeFive.lean](DegreeFive.lean) proves the induction to a connected dominating set and the terminal parity calculation that gives the additive constant.

| Source case | Lean proof |
| --- | --- |
| O1, O3, O6 and O7 | [Boundary.lean](Boundary.lean) proves the one- and two-vertex moves and the four-contact cases. |
| O2 and Lemma 1 | [Saw.lean](Saw.lean) handles a terminal one-contact vertex or a repeated pair directly. Otherwise contracting the two-splits gives a simple graph with minimum degree at least two on its nonisolated vertices. A shortest cycle supplies the even and odd expansions. |
| O4 and Lemma 2 | [TwoContacts.lean](TwoContacts.lean) counts incidences at the second layer, then treats the equal pairs and the triangle of pairs. |
| O5 and Lemma 3 | [ThreeContacts.lean](ThreeContacts.lean) proves the disjoint and equal triple cases and the degree and sibling-edge restrictions in the overlap cases. [TwoCommon.lean](TwoCommon.lean) finishes the two-common-vertex case. |
| O5 and Lemma 4 | [OneCommon.lean](OneCommon.lean) constructs the initial pair after one triple expands. [PairChain.lean](PairChain.lean) proves that the chain yields a credit-preserving expansion. |

For two common vertices, the proof groups the diagram cases by whether the two exclusive children meet. If they do, a split kills the opposite parent and one further leaf. If they do not, each shared child has room for at most one new neighbor beyond the opposite exclusive child. This count forces the next pairs to coincide, and a further split kills three leaves.

With one common vertex, the proof follows one chain toward the two children of the opposite parent. Each advance covers two children and kills the unexpanded parent, preserving credit. A return to the original covered set pays off the deficit by killing old leaves. If the chain reaches the opposite pair, the two remaining vertices that see both members of that pair become dead leaves. Induction on the number of unexpanded vertices guarantees termination. This groups the separate starting and termination configurations in Lemma 4 under the same argument.
