# Many Leaves

**Development is paused.** Google DeepMind has published [a Lean 4 formalization of the same paper](https://github.com/google-deepmind/formal-papers-2026/tree/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2609.30354) covering both the degree-seven bound and the general theorem. This repository preserves our independent implementation and the [proofs completed so far](#proof-status).

A Lean 4 formalization of Sogol Jahanbekam's *Spanning Trees with Many Leaves in Graphs of Minimum Degree at Least 7*. Every finite connected simple graph on $n$ vertices with minimum degree at least seven has a spanning tree with at least $25200n/46189$ leaves. A leaf is a vertex of degree one in the tree. [Preprint, arXiv:2609.30354v1](https://arxiv.org/abs/2609.30354v1)

The [local PDF](arxiv-2609.30354v1.pdf) is an unmodified copy of the preprint, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## What Lean checks

- **Theorem 1.** `degree_seven_many_leaves` proves the existence bound. `degree_seven_matrix_spec` proves that the executable construction returns a tree meeting it. [Degree-seven theorem](ManyLeaves/DegreeSeven.lean) · [Algorithm](ManyLeaves/Algorithm.lean)
- **Observation 2 and Lemmas 3–6.** The stage statements count degree-one vertices in the replayed partial tree. This includes a vertex whose expansion found no new children. Final attachment preserves at least that many leaves. [Stage lemmas](ManyLeaves/PaperStages.lean)
- **Theorem 7.** For every supplied minimum-degree bound `d ≥ 7`, the output has at least `eta d (lastStage d) * n` leaves. The implementation of `eta` uses the previous stage, and Lean proves that it satisfies the paper's summation formula. [General theorem](ManyLeaves/General.lean) · [Recurrence](ManyLeaves/Recurrence.lean)
- **Corollaries 8–9.** Lean computes the degree-seven fractions and checks both numerical columns for degrees 7–25 using exact rationals. The table rounds to the nearest four decimal places. For degree seven the exact coefficient lies strictly between 0.5455 and the printed 0.5456. Lean also proves that the exact recurrence coefficient exceeds `11/21` for every degree at least seven. [Table](ManyLeaves/Table.lean)

The extremal formulation defines $\ell(n,\delta)$ on labeled graphs, proves the recurrence bound for $3 \le \delta < n$, and relates $n-\ell(n,\delta)$ to connected domination for $n \ge 3$. [Extremal statements](ManyLeaves/Extremal.lean)

The algorithm starts at a maximum-degree vertex, searches for the paper's E1, E2, and E3 moves, and records their expansion order. Stage zero saves a neighboring tree vertex for each outside vertex while checking E3. After replaying the expansions, the algorithm scans those saved pairs once to attach the remaining vertices, with at most $n$ charged inspections. `constructTreeMatrix_spec` verifies the returned edges and bounds the recorded cost by `6 * n^4` in the formal query cost model. The model charges for adjacency queries and state updates. Compiled runtime also depends on the implementation of the underlying data structures. [Search](ManyLeaves/Search.lean) · [Tree construction](ManyLeaves/TreeOutput.lean) · [Cost bound](ManyLeaves/Algorithm.lean)

## Proof status

The executable leaf guarantees above are checked. The statements for the paper’s proof route and the polynomial machine-time claims still have proof placeholders. The literature comparisons that use unfinished cited results take them as explicit hypotheses. [Statement baseline](docs/ManyLeaves/STATEMENTS.md) · [Cited results](ManyLeaves/External/README.md)

## Build

Install [elan](https://lean-lang.org/install/manual/) and run these commands from the repository root. The toolchain and dependency manifest pin Lean and mathlib.

```sh
lake exe cache get \
  Mathlib.Combinatorics.SimpleGraph.Star \
  Mathlib.Combinatorics.SimpleGraph.DegreeSum \
  Mathlib.Combinatorics.Enumerative.DoubleCounting \
  Mathlib.Analysis.SpecialFunctions.Log.Basic \
  Mathlib.Computability.TuringMachine.Computable \
  Mathlib.Data.List.OfFn \
  Mathlib.Data.Rat.Floor \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum
lake build
```

## Try the construction

Save this snippet in a Lean file and run it with `lake env lean <file>`. It computes the spanning tree of the complete graph on eight vertices and reports the numbers of edges and leaves.

```lean
import ManyLeaves

open ManyLeaves in
#eval
  let out := constructTreeMatrix (by decide) (completeMatrix 8) 7
  (out.edges.card, treeLeafCount out.edges)  -- (7, 7)
```

For a custom graph, pass a symmetric, loopless Boolean adjacency matrix `AdjMatrix n` and a lower bound on its minimum degree to `constructTreeMatrix`. The specification applies to connected graphs when that lower bound is at least seven. [More examples](ManyLeaves/Examples.lean)

## Credit

The results and algorithm are due to Sogol Jahanbekam. Various generative AI models generated this Lean formalization.
