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

open Finset in
/-- Relabeling a graph preserves degree-one counts. -/
theorem leafCount_iso {V W : Type*} [Fintype V] [Fintype W]
    {F : SimpleGraph V} {H : SimpleGraph W} (e : F ≃g H) :
    leafCount F = leafCount H := by
  classical
  let L := (univ : Finset V).filter fun v => F.degree v = 1
  let M := (univ : Finset W).filter fun w => H.degree w = 1
  have hm : L.map e.toEquiv.toEmbedding = M := by
    ext w
    simp only [L, M, mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (e.degree_eq v).trans hv
    · intro hw
      refine ⟨e.symm w, ?_, by simp⟩
      simpa using (e.degree_eq (e.symm w)).symm.trans (by simpa using hw)
  change L.card = M.card
  rw [← card_map (f := e.toEquiv.toEmbedding) (s := L), hm]

end ManyLeaves.Literature
