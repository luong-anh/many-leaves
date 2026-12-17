module

public import ManyLeaves.External.Simarova.Expansion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (Expands card_insert_expanded)

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Section 4.1. Disjoint pairs of outside neighbors can be reserved so that
each unchosen covered vertex has at most one unreserved outside neighbor.
Maximality of the pair packing suffices for these properties. -/
theorem exists_pair_packing {C : Finset V}
    (htwo : ∀ r ∈ covered G C, (fresh G C r).card ≤ 2) :
    ∃ A ⊆ covered G C,
      (∀ r ∈ A, (fresh G C r).card = 2) ∧
      (A : Set V).PairwiseDisjoint (fresh G C) ∧
      ∀ r ∈ covered G C, r ∉ A → (fresh G C r \ A.biUnion (fresh G C)).card ≤ 1 := by
  classical
  let P := (covered G C).powerset.filter fun (A : Finset V) =>
    (∀ r ∈ A, (fresh G C r).card = 2) ∧ (A : Set V).PairwiseDisjoint (fresh G C)
  have hP : P.Nonempty := ⟨∅,by simp [P,Set.PairwiseDisjoint,Set.Pairwise]⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image P Finset.card hP
  obtain ⟨hsub,hsize,hdisj⟩ := mem_filter.mp hA
  have hAC := mem_powerset.mp hsub
  refine ⟨A,hAC,hsize,hdisj,?_⟩
  intro r hr hrA
  by_contra! h
  let B := A.biUnion (fresh G C)
  have hpart := card_sdiff_add_card_inter (fresh G C r) B
  change 1 < (fresh G C r \ B).card at h
  have h2 := htwo r hr
  have hB : Disjoint (fresh G C r) B :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hbig : insert r A ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hr,hAC⟩), ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · omega
      · exact hsize w hw
    · rw [coe_insert]
      exact hdisj.insert fun w hw _ => hB.mono_right (subset_biUnion_of_mem _ hw)
  have hle := hmax _ hbig
  rw [card_insert_of_notMem hrA] at hle
  omega

/-- The global attachment of the reserved pairs adds exactly two covered
vertices and one expanded vertex per pair. -/
theorem expand_pair_packing {C A : Finset V} (hAC : A ⊆ covered G C)
    (hsize : ∀ r ∈ A, (fresh G C r).card = 2)
    (hdisj : (A : Set V).PairwiseDisjoint (fresh G C)) :
    Expands G C (A ∪ C) ∧
      covered G (A ∪ C) = covered G C ∪ A.biUnion (fresh G C) ∧
      (covered G (A ∪ C)).card = (covered G C).card + 2 * A.card ∧
      (A ∪ C).card = C.card + A.card := by
  suffices h : Expands G C (A ∪ C) ∧ covered G (A ∪ C) = covered G C ∪ A.biUnion (fresh G C) by
    obtain ⟨hex,hcov⟩ := h
    refine ⟨hex,hcov,?_,?_⟩
    · rw [hcov,card_union_of_disjoint,card_biUnion hdisj,sum_const_nat hsize,Nat.mul_comm]
      rw [disjoint_biUnion_right]
      exact fun _ _ => disjoint_sdiff_self_right
    · rw [card_union_of_disjoint, Nat.add_comm]
      refine Finset.disjoint_left.mpr fun r hr hrC => ?_
      have := fresh_card_zero G hrC
      have := hsize r hr
      omega
  induction A using Finset.induction_on with
  | empty => simpa using And.intro (Expands.refl (G := G) C) (rfl : covered G C = covered G C)
  | @insert r A hr ih =>
    have hsub : A ⊆ insert r A := subset_insert r A
    obtain ⟨hex,hcov⟩ := ih (hsub.trans hAC) (fun w hw => hsize w (hsub hw)) (fun _ hx _ hy hne => hdisj (hsub hx) (hsub hy) hne)
    have hrC := hex.cover_subset (hAC (mem_insert_self r A))
    have hrB : Disjoint (fresh G C r) (A.biUnion (fresh G C)) := by
      rw [disjoint_biUnion_right]
      exact fun w hw => hdisj (mem_insert_self r A) (hsub hw) (fun e => hr (e ▸ hw))
    have hremain : fresh G (A ∪ C) r = fresh G C r := by
      ext v
      rw [GriggsWu.mem_fresh, hcov, mem_union]
      constructor
      · exact fun ⟨ha,h⟩ => (GriggsWu.mem_fresh G).mpr ⟨ha,fun hv => h (.inl hv)⟩
      · intro hv
        obtain ⟨ha,hout⟩ := (GriggsWu.mem_fresh G).mp hv
        exact ⟨ha,fun h => h.elim hout (Finset.disjoint_left.mp hrB hv)⟩
    have hp : 0 < (fresh G (A ∪ C) r).card := by
      rw [hremain,hsize r (mem_insert_self r A)]
      decide
    rw [insert_union, covered_expand G hrC, hcov, hremain, biUnion_insert, union_assoc,
      union_comm (A.biUnion (fresh G C))]
    exact ⟨hex.step hrC hp,rfl⟩

end ManyLeaves.Literature.Simarova
