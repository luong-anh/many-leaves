# Statement baseline

The source is Sogol Jahanbekam’s *Spanning Trees with Many Leaves in Graphs of Minimum Degree at Least 7*, version 1. The numbered TeX lines below refer to that version. [arXiv:2609.30354v1](https://arxiv.org/abs/2609.30354v1)

| TeX lines | Coverage |
| --- | --- |
| 23–59 | `IntroStatements` states the extremal convention, the connected-domination identity and its attainment, Linial’s conjecture at fixed degree, its small-degree cases and large-degree failure, the inherited bound, and the 4-regular decision problem. `External` states the cited degree 3–6 bounds, the sharpness construction, the random-regular estimate, and the connected-domination bounds. `PaperResults` states Theorem 1, its extremal implication, and the introductory numerical comparisons. |
| 65–105 | `Defs` describes the stage parameters, expansion history, stage traces and output. `StageStatements` states parent uniqueness, the initial star, expansion status, Observation 2, the E3 path, vertex partition, growth, stage cost, final attachment, the leaf census and Lemma 3. |
| 109–157 | `StageStatements` states stage domination, Lemma 4, the three gain estimates, the ceiling comparison, Lemma 5, the exact cut count and Lemma 6. |
| 159–199 | `StageStatements` gives the coefficient order, strict initial inequality, base bound, summation by parts, Equation (1) and the induction target. `PaperResults` connects the exact recurrence to the executable coefficient and states Theorem 7 for all complete legal runs, including existence of a run and the uniform extremal conclusion. |
| 201–247 | `PaperResults` states Corollaries 8 and 9 and the quantitative parts of Remark 10. `StageStatements.remark11` gives the proved search and attachment operation bounds. `PaperResults.theorem1_polynomial` is the outstanding machine-time claim for the degree-seven specialization. |

Each label in the route table identifies a source claim. It includes the original wording of the two historical comparison entries and the qualitative remark about rational heights. [Paper route inventory](paper_routes.tsv)

## Interpretation of the paper

- Extremal statements use feasible orders `d < n`. The connected-domination identity uses `n ≥ 3`. For the graph with two vertices joined by an edge, there are two tree leaves and the connected domination number is one. The singleton also satisfies the identity.
- The small-degree recurrence applies to degrees 3 through 6. At degree 2 the initial coefficient divides by zero in the rational formula as printed, and the prescribed last stage is negative.
- Expanding a leaf changes its leaf status exactly when the expansion adds a child. Lemma 5 already accounts for empty expansion in E1 and E3.
- Corollary 9 and the abstract use the exact guarantee with decimals displayed to four places. The leaf-bound column rounds upward at degrees 7, 14, 17, 18, 19, 22, 23 and 24. Corollary 8 uses the strict lower comparison with 0.5455.
- The comparison guaranteed by Corollary 9 is to the inherited coefficient 11/21. Alon’s earlier Theorem 2.3 gives an explicit coefficient exceeding 11/21 at degree 13. Lean checks the strict coefficient inequality in `alon_degree13`. The cited domination theorem and its leaf consequence are proved in Lean. The abstract’s general priority claim is recorded as a historical assertion. [Alon, Theorem 2.3](https://web.math.princeton.edu/~nalon/PDFS/nonleaves1.pdf#page=3)
- The statement about rapidly growing heights gives no rate or quantifiers. The open status of Linial’s conjecture at degree six is a literature question. The conjecture itself is represented by the proposition `LinialAt`.

## Representations

- The shared Challenge definitions use labeled vertices, exact rational arithmetic, and degree-one leaves. The `StatementBridges` lemmas identify spanning bundled subgraphs with trees on all ambient vertices and preserve degrees and leaf guarantees under relabeling. They also connect the core definition of connected domination to connectivity of the induced graph.
- `parameter_ceilings` identifies the natural integer formulas with the paper’s ceilings on the valid range. `coefficient_recurrence` exposes the printed sum formula, with summation over `1 ≤ j < i`. The executable uses an equivalent adjacent-stage recurrence.
- `Trace.history`, `available_iff_legal` and `executable_isOutput` connect a search-state trace to the tree built by replay, the leaf-based move conditions, and the cached parent choices. The stage estimates count actual degrees in the replayed trees. The library retains the existing auxiliary argument on expanded-core counts.
- Theorem 1 uses a single finite-alphabet Turing machine over binary adjacency matrices. The matrix conversion preserves adjacency and degree. The matrix code stores the order in unary followed by a separator and the entries in row order. The executable’s graph correctness already has a matrix formulation. The polynomial-time implementation in this machine model is a proof obligation distinct from the existing polynomial operation count. For Remark 11, the linear attachment cost counts processing cached parent choices and elementary graph updates. `remark11_polynomial` states the uniform machine-time claim with the degree supplied in the input.

## Citation scope

The [cited results ledger](../../ManyLeaves/External/README.md) records which proofs are checked and which source results remain explicit hypotheses.

Kleitman–West’s Theorems 1, 2 and 4 supply the divisible-order sharpness witnesses and degree-three and degree-four estimates. The degree-five estimate is stated for minimum degree five and Simarova’s bound for minimum degree six. The exact-minimum spanning-subgraph reduction is stated separately to transport those bounds to minimum degree at least the cited value. Storer’s cubic reference is covered by the degree-three guarantee on cubic graphs. [Kleitman–West](https://dwest.web.illinois.edu/pubs/manyleaf.pdf) · [Griggs–Wu](https://doi.org/10.1016/0012-365X(92)90331-9) · [Simarova](https://www.mathnet.ru/eng/znsl6525) · [Storer](https://doi.org/10.1016/0020-0190(81)90141-1)

The random-regular statement fixes a sufficiently large degree before varying the order over the admissible parity class. Alon’s 1990 article proves a hypergraph transversal estimate. Alon–Wormald gives the random regular domination argument used for the graph statement. The Caro–West–Yuster estimate is stated in the leading-coefficient form used in the introduction. The Garey–Johnson citation is the hardness of the threshold decision problem on 4-regular graphs, which implies hardness of finding an optimal tree. [Alon 1990](https://web.math.princeton.edu/~nalon/PDFS/Publications/Transversal%20numbers%20of%20uniform%20hypergraphs.pdf) · [Alon–Wormald](https://users.monash.edu/~nwormald/papers/stars.pdf#page=4) · [Caro–West–Yuster](https://doi.org/10.1137/S0895480199353780) · [Garey–Johnson, ND2](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf#page=109)
