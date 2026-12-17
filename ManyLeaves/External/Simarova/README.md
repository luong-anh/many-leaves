# Simarova’s degree-six bound

E. N. Simarova proves that every connected simple graph of minimum degree six
has a spanning tree with at least $11n/21$ leaves. The Russian original
appeared in 2017, pp. 112–131, and the English translation in 2019,
pp. 542–553. Jahanbekam uses the coefficient as a comparison for larger
minimum degrees. `DegreeSixBound` states the exact-degree form and
`Paper.simarova_inherited` transfers it to minimum degree at least six.
[Russian original](https://www.mathnet.ru/eng/znsl6525) ·
[English translation](https://doi.org/10.1007/s10958-018-4132-2)

| Source | Lean status |
| --- | --- |
| Sections 1–2 | [Expansion.lean](Expansion.lean) defines the scaled potential $8L+M-5N$, proves the initial star bound, and checks the elementary moves for three or more new children and outside stars. The closed-neighborhood representation covers all neighbors of each expanded vertex. This subsumes attaching extra children to an internal vertex in Section 2.2. |
| Section 3, through Corollary 1 | [DistanceTwo.lean](DistanceTwo.lean) reduces a stalled distance-two configuration to a boundary vertex with three old neighbors and three pairwise adjacent outside neighbors of degree six. The proof counts old contacts across the second vertex’s closed neighborhood and exchanges the roles of the outside neighbors. It also bounds the remaining neighbors after the expansion and derives Corollary 1 by counting. Lemma 5 and the subsequent overlap cases remain. |
| Section 4 | [PairPacking.lean](PairPacking.lean) constructs disjoint pairs of reserved outside neighbors and counts their attachment. A maximal packing suffices to give at most one unreserved outside neighbor per unchosen covered vertex. The local moves, the loss bound for the global attachment, and the treatment of later expansions remain. |
| Section 5 | [SingleContact.lean](SingleContact.lean) proves a potential-preserving move when every outside vertex has a covered neighbor and each covered vertex has at most one outside neighbor. A vertex of maximum outside degree gives one proof for the four cases. |
| Section 6 | [Expansion.lean](Expansion.lean) derives $11n/21$ from the terminal loss and incidence counts. [Bound.lean](Bound.lean) combines the verified steps into `leaf_bound_of_completion`, which takes the remaining distance-two and global completion lemmas explicitly. |

The introduction and Remark 10 still take `DegreeSixBound` as a named
hypothesis pending the remaining expansion proofs.
