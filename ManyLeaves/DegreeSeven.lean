module

public import ManyLeaves.General
public import ManyLeaves.Table
import Mathlib.Tactic.NormNum

public section
open SimpleGraph
namespace ManyLeaves

/-- The existence part of Theorem 1, by specializing Theorem 7 to degree seven. -/
theorem degree_seven_many_leaves {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hmin : ∀ v, 7 ≤ G.degree v) :
    HasManyLeaves G := by
  obtain ⟨T, span, tree, h⟩ := general_many_leaves (by decide : 7 ≤ 7) hG hmin
  exact ⟨T, span, tree, (degree_seven_bound_iff ..).mp h⟩

end ManyLeaves
