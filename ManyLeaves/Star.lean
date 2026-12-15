module

public import ManyLeaves.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

public section
open SimpleGraph Finset
namespace ManyLeaves

/-- On eight vertices, the star centered at zero witnesses the bound for the complete graph. -/
theorem eight_vertex_star :
    ∃ T : (⊤ : SimpleGraph (Fin 8)).Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧
      (leaves T).card = 7 ∧ 25200 * Fintype.card (Fin 8) ≤ 46189 * (leaves T).card := by
  let F := starGraph (0 : Fin 8)
  let T := (⊤ : SimpleGraph (Fin 8)).toSubgraph F le_top
  have span : T.IsSpanning := toSubgraph.isSpanning F le_top
  have htree : T.coe.IsTree := (T.spanningCoeEquivCoeOfSpanning span).isTree_iff.mp (isTree_starGraph 0)
  have hleaves : leaves T = univ.erase 0 := by
    classical
    ext v
    by_cases h : v = 0
    · subst v
      simp [leaves, T, F, degree_starGraph_center]
    · simp [leaves, T, F, degree_starGraph_of_ne_center h, h]
  have hc : (leaves T).card = 7 := by rw [hleaves]; decide
  exact ⟨T, span, htree, hc, by rw [hc]; decide⟩

end ManyLeaves
