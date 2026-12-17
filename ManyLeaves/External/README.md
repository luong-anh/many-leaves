# Cited results

The main leaf bounds of the paper use the local stage analysis. The cited graph results below supply the historical comparisons and the discussion of Linial’s conjecture.

| Source | Lean status |
| --- | --- |
| **Alon, Theorem 2.3** | `Alon.bound` proves the connected-domination bound with the exact logarithm, constant 4 and additive term −2. `Paper.alon_leaf_ratio` translates it to the paper’s extremal leaf count. [Source](https://web.math.princeton.edu/~nalon/PDFS/nonleaves1.pdf#page=3) |
| **Caro–West–Yuster, Theorem 1.1** | `CaroWestYuster.connectedDomination` proves the asymptotic form cited in the introduction by applying Alon’s explicit estimate. The degree threshold depends only on the relative error. [Source](https://doi.org/10.1137/S0895480199353780) |
| **Kleitman–West, Theorems 1, 2 and 4** | `divisibleOrderUpperBound` proves Theorem 1 on orders divisible by $d+1$. `degreeThree` and `degreeFour` prove Theorems 2 and 4 with the exact bounds $n/4 + 2$ and $(2n+8)/5$. [Source](https://dwest.web.illinois.edu/pubs/manyleaf.pdf) |
| **Griggs–Wu, Theorem 2** | `leaf_bound_of_three_contact_overlap` reduces the bound to two configurations in O5. `Paper.linial_small` takes `DegreeFiveBound` explicitly. [Proof and remaining cases](GriggsWu/README.md) |
| **Simarova** | `DegreeSixBound` names the outstanding source result. `Paper.simarova_inherited` takes it explicitly and transports the spanning tree to graphs of greater minimum degree. [Source](https://www.mathnet.ru/eng/znsl6525) |
| **Alon–Wormald and Wormald** | `RandomNonleaves` and `ConnectedWithHighProbability` name the outstanding fixed-degree probability estimates. Lean constructs a nonempty regular-graph sample space at arbitrarily large admissible orders and proves that the two estimates give connected counterexamples to Linial’s conjecture. [Alon–Wormald](https://users.monash.edu/~nwormald/papers/stars.pdf#page=4) · [Wormald](https://research.monash.edu/en/publications/the-asymptotic-connectivity-of-labelled-regular-graphs/) |
| **Garey–Johnson, ND2** | `Paper.Complexity.GareyJohnsonDegreeFourHard` names the open formalization of the 4-regular restriction. This historical assertion has no callers in the proof of the leaf bounds. [Source](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf#page=109) |

## Alon’s argument

The proof uses independent vertex selection and then adds every missed vertex. The binomial reciprocal identity controls the contribution of the selected vertices. For a vertex added to repair domination, the contribution is at most one. This inequality also covers two adjacent missed vertices, whose degrees in the completed induced graph can be positive. The finite sum and its normalization are checked directly in Lean.

Connectivity is obtained by merging components. When there are more than `n / (d+1)` components, the closed neighborhoods of component representatives cannot be pairwise disjoint, so one added vertex merges components. At or below the threshold at most two added vertices suffice per merge. This gives the affine extension-cost bound used in the formalization, equivalent to the supporting-line estimate at `2n / (d+1)` in Alon’s averaging argument. [Alon, proof of Theorem 2.3](https://web.math.princeton.edu/~nalon/PDFS/nonleaves1.pdf#page=5)

## Kleitman–West’s degree-three bound

The proof grows the connected set of expanded vertices. Its closed neighborhood is the set covered by the partial tree and its boundary consists of the unexpanded leaves. A boundary vertex whose neighbors are all covered is dead and persists through every subsequent expansion. The proof checks the three expansion rules against the potential $3L+M-N$, where $L$ counts boundary leaves, $M$ counts dead leaves and $N$ counts covered vertices. The terminal move raises the potential by at least two. Once the set of expanded vertices dominates the graph, a spanning tree of that set with one edge to each outside vertex supplies the required leaf count. [Kleitman–West, Theorem 2](https://dwest.web.illinois.edu/pubs/manyleaf.pdf#page=2)

## Kleitman–West’s divisible-order upper bound

For $n=m(d+1)$, the witness joins $m$ copies of $K_{d+1}$ with one edge deleted in each copy. The added edges run cyclically between the endpoints of the deleted edges. For one block the witness is $K_{d+1}$. The counting proof restricts a spanning tree to each block and uses the forest edge formula to bound the total number of components. A connected block contributes an interior nonleaf and a nonleaf at each endpoint of a retained edge between blocks. If a block splits into two components and retains both edges between blocks, at least one endpoint is a nonleaf. Summing gives at least $3m-2$ nonleaves. `Paper.linial_coefficient_sharp` uses arbitrarily large divisible orders to rule out any larger coefficient with a fixed additive constant. [Kleitman–West, Theorem 1](https://dwest.web.illinois.edu/pubs/manyleaf.pdf#page=2)

## Kleitman–West’s degree-four bound

The proof uses the same connected set of expanded vertices with potential $4L+M-2N$. The first three rules give elementary expansions. The other four use live sequences, in which each step after the first covers two new vertices. A longest linear sequence either yields an admissible expansion or can be rerouted to kill an additional leaf. The terminal gain and the initial star give the exact constant $8/5$. When the last rule ends a live sequence of length three, the proof can start at an edge whose covered set already supplies eight units of credit. The connected dominating set then gives a spanning tree and the extremal guarantee used in the paper. [Kleitman–West, Theorem 4](https://dwest.web.illinois.edu/pubs/manyleaf.pdf#page=4)

## Remaining work

The current Mathlib pin supplies graph connectivity, induced graphs, component quotients, finite counting and binomial coefficients. Searches of its graph modules and public Lean developments located an independent formalization of the leaf–domination equivalence and candidate complexity libraries for Cook–Levin. The degree-five and degree-six bounds and the 4-regular reduction still need proofs at this pin. [Graph equivalence development](https://github.com/ssenge/eth-corollaries) · [Cook–Levin development](https://github.com/starpos/lean-np-complete)

The remaining small-degree layer needs the overlapping-triple expansions for degree five and the separate degree-six extremal analysis. The random-regular layer needs pairing-model counts and a transfer to uniformly sampled simple graphs. The hardness layer needs the restricted graph reduction, correctness and a polynomial-time encoding bridge to a compatible complexity library. The source propositions represent temporary proof obligations.
