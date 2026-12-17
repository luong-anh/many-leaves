module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section
namespace ManyLeaves.Literature

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- Degree-one vertices of a tree represented on the ambient vertex type. -/
noncomputable def leafCount (F : SimpleGraph V) : ℕ := by
  classical exact (Finset.univ.filter fun v => F.degree v = 1).card

/-- A spanning tree meeting a rational lower bound, without rounding the bound. -/
def HasLeafBound (G : SimpleGraph V) (q : ℚ) : Prop :=
  ∃ F : SimpleGraph V, F ≤ G ∧ F.IsTree ∧ q ≤ (leafCount F : ℚ)

end ManyLeaves.Literature
