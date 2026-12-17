# Simarova’s degree-six bound

E. N. Simarova proves that a connected simple graph on $n$ vertices with
minimum degree six has a spanning tree with at least $11n/21$ leaves. The
Russian original appeared in 2017, pp. 112–131, and the English translation in
2019, pp. 542–553. Jahanbekam uses the coefficient for comparison at larger
minimum degrees. [Russian original](https://www.mathnet.ru/eng/znsl6525) ·
[English translation](https://doi.org/10.1007/s10958-018-4132-2)

[Bound.lean](Bound.lean) assembles Simarova’s dead-leaf argument. The proof of
`leaf_bound` works whenever every vertex has degree at least six.
`degree_six_bound` proves the exact-degree statement `DegreeSixBound`.
Jahanbekam’s introduction and Remark 10 use `leaf_bound` directly.
[Paper comparisons](../../IntroStatements.lean)

| Source | Lean proof |
| --- | --- |
| Sections 1–2 | [Expansion.lean](Expansion.lean) scales the potential to $8L+M-5N$, verifies the initial star, and checks the elementary moves. Expanding a vertex covers its entire neighborhood, which also accounts for the internal attachments in Section 2.2. |
| Section 3 | [DistanceTwo.lean](DistanceTwo.lean) derives the triangle and Corollary 1. [DistanceTwoOverlap.lean](DistanceTwoOverlap.lean) proves the three extra neighbors form a clique. [OverlapCounting.lean](OverlapCounting.lean) counts incidences from Corollary 1, ruling out disjoint triples and intersections of size one. The union has size three or four. [OverlapCompletion.lean](OverlapCompletion.lean) handles those possibilities and verifies the expansions of Figures 13–15. |
| Sections 4.1–4.2 | [PairPacking.lean](PairPacking.lean) chooses a largest disjoint packing, which supplies the residual one-neighbor property used from the source’s minimum saturating packing. [SelectiveExpansion.lean](SelectiveExpansion.lean) attaches chosen children and accounts for leaves whose remaining neighbors are all reserved. It registers advance credits at initialization. [LocalRepair.lean](LocalRepair.lean) preserves them through the local attachments and leaves each expanded vertex with no unreserved neighbor outside the partial tree. |
| Section 4.3 | [NormalizedAttachment.lean](NormalizedAttachment.lean) counts three, four, or five old contacts per attached unreserved vertex. The proof keeps vertices of the source’s set $R$ with more than five old contacts for the global attachment, since five suffice. [GlobalAttachment.lean](GlobalAttachment.lean) chooses a parent for each attached vertex, counts the new dead leaves from the number of newly expanded vertices, and bounds the loss by $2y+z$ in the scaled potential. |
| Sections 4.3–5 | [AfterAttachment.lean](AfterAttachment.lean) uses the original contacts to pay for any subsequent two-neighbor expansion. [SingleContact.lean](SingleContact.lean) combines the Section 5 cases by choosing a vertex of maximum outside degree. [GlobalCompletion.lean](GlobalCompletion.lean) combines these steps with the single lossy attachment. |
| Section 6 | [Expansion.lean](Expansion.lean) derives $2y+z\le 2n/7$ and the $11n/21$ leaf bound. The Russian original’s interim prose on p. 130 prints a factor $2/5$ where the preceding display and the final calculation on p. 131 use $1/5$. Lean follows the displays. |
