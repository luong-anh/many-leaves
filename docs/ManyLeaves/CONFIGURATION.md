# ManyLeaves formalization configuration

## Paper and scope

- One paper, *Spanning Trees with Many Leaves in Graphs of Minimum Degree at Least 7* by Sogol Jahanbekam, submitted on 24 September 2026. The source of record is [arXiv:2609.30354v1](https://arxiv.org/abs/2609.30354v1).
- The [arXiv TeX source archive](https://arxiv.org/src/2609.30354v1) identifies `jahanbekam-delta7-general.tex` as its main file. Its SHA-256 is `f0eeb6325583be13cb9c8ba9806cc3f6dd1227551b53ff9bc7377afbfba04bd7`. The preprint is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- The scope is the claims, arguments and cited results of that paper. Run one workflow phase per request.

## Repository and toolchain

| Setting | Configuration |
| --- | --- |
| Branch | `formalize-many-leaves` in the existing repository. Use a local commit for each milestone. |
| Starting point | Existing compiled formalization at `1f4bffed99ea5ceffccdca6faa3dc3331b1f5dfa`. The project history already contains the original import at `d3be684`. |
| Name and layout | Keep package `many-leaves` and Lean library `ManyLeaves`. Use `docs/ManyLeaves/` and, for packaging, `palomar/ManyLeaves/`. |
| Inventory pins | Lean `v4.36.0` and Mathlib `v4.36.0` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. |
| Project pins | Lean `v4.37.0` and Mathlib `v4.37.0` at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The shared Verso dependencies `Cli` and `plausible` have matching revisions. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.37.0) · [Mathlib release](https://github.com/leanprover-community/mathlib4/releases/tag/v4.37.0) · [Palomar minimum](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/toolchains.json) |
| Libraries | Mathlib is the only direct dependency. The paper's main proofs use no cited theorem. The degree 3–6 guarantees in the historical comparisons are candidates for a reusable extremal graph theory package once their statements and use are reviewed. |
| Compilation | Enabled. The default build includes `ManyLeaves` and the `Palomar` placeholders. It passed with 2777 jobs on the project pins. |
| Packaging | Local Palomar packaging is the target. Comparator needs Linux with bubblewrap, which is unavailable on the current macOS host. |
| Publishing | Ask separately before pushing, creating a remote repository, changing visibility, running Palomar preflight, submitting or registering. |
| Credit | Sogol Jahanbekam is the paper's author. Git history records Anh Luong as the author of the original formalization commit. Confirm the human credits and maintainer for release. |
| Code license | The repository has no code license file. Apache-2.0 is the workflow default to confirm for release. |

A baseline axiom spot check found only `propext`, `Classical.choice` and `Quot.sound` for `degree_seven_many_leaves`, `general_many_leaves`, `constructTreeMatrix_spec` and `table_verified`. The full declaration audit is in Phase 6.

## Library layout

The existing modules under `ManyLeaves/` group the paper's results by topic. `ManyLeaves.lean` is the public import.

| Paper section | Lean modules |
| --- | --- |
| Introduction and Theorem 1 | `Extremal`, `DegreeSeven` |
| Algorithm and final attachment | `Basic`, `Search`, `TreeOutput`, `Attachment`, `Algorithm` |
| Stage analysis and Theorem 7 | `Stages`, `PaperStages`, `Recurrence`, `General` |
| Corollaries and numerical remarks | `Table` |

New general lemmas belong under `ManyLeaves/Basic/`. Source-specific statements and adapters for the historical comparisons belong under `ManyLeaves/External/`. The Palomar library has separate roots for the Challenge and Solution placeholders in `palomar/ManyLeaves/`. [Paper proof dependencies](paper_routes.tsv)

## Version and prior-work search

Checked 16 December 2026. The unversioned arXiv record lists v1 as its sole version. A title and author search turned up no separate journal version or erratum. [arXiv submission history](https://arxiv.org/abs/2609.30354) · [DBLP author index](https://dblp.org/pid/133/2852.html)

The existing ManyLeaves project was the only matching formalization located. Searches used the arXiv ID, author, title, and exact bound in GitHub, Lean Zulip, and Palomar's public index. Preliminary checks for related results used Formal Conjectures and Mathlib's graph sources and documentation, with searches for Kleitman–West, Griggs–Wu, Simarova and the connected-domination identity. Mathlib provides the underlying graph and tree API. The inventory will determine what the paper uses from its references and which exact results can be reused. [Palomar index snapshot endpoint](https://data.palomar-registry.org/recent.json) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) · [Mathlib graph API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Acyclic.html)

## Open decisions

- Before the statement baseline, review the exact bounds and table rounding, the domains of the recurrence and connected-domination identity, and the historical comparisons.
- Before Comparator verification, select a Linux environment with bubblewrap.
- Before release, confirm the formalization's human credits, maintainer, code license, and permissions for each external action.
