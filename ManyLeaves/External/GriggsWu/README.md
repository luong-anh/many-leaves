# Griggs–Wu's degree-five bound

Theorem 2 of J. R. Griggs and M. Wu, *Spanning trees in graphs of minimum degree 4 or 5*, Discrete Mathematics 104 (1992), pp. 167–183, gives a spanning tree with at least $n/2+2$ leaves in every connected simple graph of minimum degree at least five. Jahanbekam cites the degree-five guarantee for the introduction and Remark 10. `DegreeFiveBound` states the exact-minimum case used by the existing extremal comparison, which transfers spanning trees along spanning subgraphs. [Source, Section 3](https://doi.org/10.1016/0012-365X(92)90331-9)

[Expansion.lean](Expansion.lean) reuses the connected set of expanded vertices, the covered set and the dead leaves from the Kleitman–West development. Its integer potential is four times Griggs–Wu's auxiliary cost. The initial star uses degree at least five on even orders and at least six on odd orders, by the degree-sum formula. [DegreeFive.lean](DegreeFive.lean) proves the induction to a connected dominating set and the terminal parity calculation that gives the additive constant.

| Source case | Lean proof |
| --- | --- |
| O1, O3, O6 and O7 | [Boundary.lean](Boundary.lean) proves the one- and two-vertex moves and the four-contact cases. |
| O2 and Lemma 1 | [Saw.lean](Saw.lean) handles a terminal one-contact vertex or a repeated pair directly. Otherwise contracting the two-splits gives a simple graph with minimum degree at least two on its nonisolated vertices. A shortest cycle supplies the even and odd expansions. |
| O4 and Lemma 2 | [TwoContacts.lean](TwoContacts.lean) counts incidences at the second layer, then treats the equal pairs and the triangle of pairs. |
| O5 and Lemmas 3–4 | [ThreeContacts.lean](ThreeContacts.lean) proves the initial reductions and the disjoint and equal triple cases. It also proves the degree and sibling-edge restrictions in the overlapping cases. |

`leaf_bound_of_three_contact_overlap` reduces Theorem 2 to the local expansions when the triples share exactly one or exactly two vertices. Finishing that input requires the two-common-vertex configurations in Lemma 3 and the one-common-vertex configurations and chain termination in Lemma 4. `DegreeFiveBound` remains an explicit hypothesis of the paper results that use it.
