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
  rw [degree_seven_stages.1, degree_seven_stages.2.2.2.2, div_mul_eq_mul_div] at h
  have bound := (div_le_iff₀ (by decide : (0 : ℚ) < 46189)).mp h
  refine ⟨T, span, tree, ?_⟩
  rw [mul_comm _ (46189 : ℚ)] at bound
  exact_mod_cast bound

end ManyLeaves
