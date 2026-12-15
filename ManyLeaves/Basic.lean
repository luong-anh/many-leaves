module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section
open SimpleGraph Finset
namespace ManyLeaves

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Ambient vertices of degree one in the subgraph. -/
noncomputable def leaves (T : G.Subgraph) : Finset V := by
  classical exact univ.filter fun v => T.degree v = 1

/-- The existence assertion of Theorem 1, with its fraction cleared. -/
def HasManyLeaves (G : SimpleGraph V) : Prop :=
  ∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧
    25200 * Fintype.card V ≤ 46189 * (leaves T).card

/-- A connected core, described by paths using only its internal edges. -/
structure Core (G : SimpleGraph V) (r : V) (C : Finset V) : Prop where
  root_mem : r ∈ C
  reach : ∀ (H : SimpleGraph V),
    (∀ u ∈ C, ∀ v ∈ C, G.Adj u v → H.Adj u v) → ∀ v ∈ C, H.Reachable r v

variable [DecidableEq V] [DecidableRel G.Adj]

/-- Closed neighborhood. For a core of expanded vertices this is the covered tree vertex set. -/
def covered (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Finset V :=
  C ∪ univ.filter (fun v => ∃ u ∈ C, G.Adj u v)

@[simp] theorem mem_covered {v : V} {C : Finset V} :
    v ∈ covered G C ↔ v ∈ C ∨ ∃ u ∈ C, G.Adj u v := by simp [covered]

theorem subset_covered (C : Finset V) : C ⊆ covered G C :=
  fun _ h => mem_covered.mpr (.inl h)

theorem covered_mono {C D : Finset V} (h : C ⊆ D) : covered G C ⊆ covered G D := by
  intro v hv
  rcases mem_covered.mp hv with hC | ⟨u, hu, huv⟩
  · exact subset_covered _ (h hC)
  · exact mem_covered.mpr (.inr ⟨u, h hu, huv⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Core.singleton (r : V) : Core G r {r} := by
  constructor
  · simp
  · intro H _ v hv
    obtain rfl : v = r := by simpa using hv
    exact .refl _

theorem Core.insert {r w : V} {C : Finset V} (hC : Core G r C) (hw : w ∈ covered G C) :
    Core G r (insert w C) := by
  by_cases hin : w ∈ C
  · simpa [Finset.insert_eq_of_mem hin] using hC
  obtain ⟨u, hu, huw⟩ := (mem_covered.mp hw).resolve_left hin
  refine ⟨mem_insert_of_mem hC.root_mem, ?_⟩
  intro H hedge v hv
  have old := hC.reach H (fun a ha b hb => hedge a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
  rcases mem_insert.mp hv with rfl | hv
  · exact (old u hu).trans (hedge u (mem_insert_of_mem hu) _ (mem_insert_self ..) huw).reachable
  · exact old v hv

end ManyLeaves
