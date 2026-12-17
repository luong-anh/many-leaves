module

public import ManyLeaves.External.Simarova.DistanceTwo
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (touching touching_partition mem_fresh)

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Section 3. Each triangle vertex has three extra neighbors, and
Corollary 1 makes each extra neighbor occur in at least two triples. -/
theorem distance_two_extra_counts {C : Finset V} (hd : ∀ v, 6 ≤ G.degree v)
    (hn : ¬ Progress G C) {r a b : V} (hr : r ∈ covered G C)
    (ha : a ∈ fresh G C r) (hab : G.Adj a b) (hb : (touching G C b).card = 0) :
    let A := fresh G C a
    let P := fun t => fresh G C t \ insert a A
    let X := A.biUnion P
    A.card = 3 ∧ (∀ t ∈ A, (P t).card = 3) ∧
      (∀ v ∈ X, 2 ≤ (A.filter fun t => v ∈ P t).card) := by
  intro A P X
  obtain ⟨_, hA, _, htriangle, _, _⟩ := distance_two_triangle G hd hn hr ha hab hb
  have haC := ((mem_fresh G).mp ha).2
  have haA : a ∉ A := fun h => ((mem_fresh G).mp h).1.ne rfl
  have hQ (t : V) (ht : t ∈ A) : insert a A ⊆ insert t (fresh G C t) := by
    have hadj := ((mem_fresh G).mp ht).1
    have hsub := (distance_two_constraints G hd hn hr ha hadj (htriangle t ht).1).2.2.2.2
    exact insert_subset_iff.mpr ⟨mem_insert_of_mem ((mem_fresh G).mpr ⟨hadj.symm, haC⟩),
      subset_union_right.trans hsub⟩
  have hPc (t : V) (ht : t ∈ A) : (P t).card = 3 := by
    obtain ⟨hz, hd₆⟩ := htriangle t ht
    have htc := touching_partition G C t
    have he : insert t (fresh G C t) \ insert a A = P t := by
      ext v
      simp only [P, mem_sdiff, mem_insert]
      grind
    have hs := card_sdiff_of_subset (hQ t ht)
    have hnot : t ∉ fresh G C t := fun h => ((mem_fresh G).mp h).1.ne rfl
    rw [he, card_insert_of_notMem hnot, card_insert_of_notMem haA] at hs
    change A.card = 3 at hA
    omega
  refine ⟨hA, hPc, ?_⟩
  intro v hv
  obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv
  obtain ⟨hvt', hvQ⟩ := mem_sdiff.mp hvt
  have hva : v ≠ a := fun h => hvQ (h ▸ mem_insert_self a A)
  have hat := ((mem_fresh G).mp ht).1
  obtain ⟨w, hw, hwt, hvw⟩ :=
    distance_two_common_neighbor G hd hn hr ha hat (htriangle t ht).1 hvt' hva
  have hvw' : v ∈ P w :=
    mem_sdiff.mpr ⟨(mem_fresh G).mpr ⟨hvw.symm, ((mem_fresh G).mp hvt').2⟩, hvQ⟩
  have hsub : {w, t} ⊆ A.filter (fun x => v ∈ P x) :=
    insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hw, hvw'⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨ht, hvt⟩)⟩
  simpa [card_pair hwt] using card_le_card hsub

omit [Fintype V] [DecidableRel G.Adj] in
/-- Counting incidences across the three extra-neighbor triples gives either
three or four distinct vertices. With four, one vertex belongs to every
triple. -/
theorem extra_triple_union {A : Finset V} {P : V → Finset V}
    (hA : A.card = 3) (hP : ∀ t ∈ A, (P t).card = 3)
    (hfreq : ∀ v ∈ A.biUnion P, 2 ≤ (A.filter fun t => v ∈ P t).card) :
    let X := A.biUnion P
    3 ≤ X.card ∧ X.card ≤ 4 ∧
      (X.card = 4 → ∃ f ∈ X, ∀ t ∈ A, f ∈ P t) := by
  intro X
  have hsub (t : V) (ht : t ∈ A) : P t ⊆ X := subset_biUnion_of_mem _ ht
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < A.card by omega)
  have hlow : 3 ≤ X.card := (hP t ht).symm ▸ card_le_card (hsub t ht)
  let F := fun v : V => A.filter fun t => v ∈ P t
  have hsum : ∑ v ∈ X, (F v).card = 9 := by
    change (∑ v ∈ X, (A.bipartiteBelow (fun t v => v ∈ P t) v).card) = 9
    rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun t v => v ∈ P t) (s := A) (t := X)]
    have hrow (u : V) (hu : u ∈ A) :
        X.bipartiteAbove (fun t v => v ∈ P t) u = P u :=
      Subset.antisymm (fun _ h => ((mem_bipartiteAbove (r := fun t v => v ∈ P t)).mp h).2)
        (fun _ h => (mem_bipartiteAbove (r := fun t v => v ∈ P t)).mpr ⟨hsub u hu h, h⟩)
    rw [sum_congr rfl (fun u hu => congrArg card (hrow u hu)), sum_const_nat hP, hA]
  have hhigh : 2 * X.card ≤ 9 := by
    rw [← hsum]
    calc
      2 * X.card = ∑ _v ∈ X, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum hfreq
  refine ⟨hlow, by omega, fun hX => ?_⟩
  by_contra! h
  have hn (v : V) (hv : v ∈ X) : (F v).card ≤ 2 := by
    obtain ⟨u, hu, hnot⟩ := h v hv
    have hsub' : F v ⊆ A.erase u := by
      intro w hw
      obtain ⟨hwa, hwp⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨fun he => hnot (he ▸ hwp), hwa⟩
    have hl := card_le_card hsub'
    rw [card_erase_of_mem hu, hA] at hl
    exact hl
  have hlt : 9 ≤ 2 * X.card := by
    rw [← hsum]
    calc
      _ ≤ ∑ _v ∈ X, (2 : ℕ) := sum_le_sum hn
      _ = _ := by simp [Nat.mul_comm]
  omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Two vertices that each belong to two of three triples occur together
in some triple, so the three clique conditions give a clique on the union. -/
theorem extra_triple_clique {A : Finset V} {P : V → Finset V}
    (hA : A.card = 3)
    (hfreq : ∀ v ∈ A.biUnion P, 2 ≤ (A.filter fun t => v ∈ P t).card)
    (hP : ∀ t ∈ A, (P t : Set V).Pairwise G.Adj) :
    (A.biUnion P : Set V).Pairwise G.Adj := by
  intro e he f hf hef
  change e ∈ A.biUnion P at he
  change f ∈ A.biUnion P at hf
  let L := A.filter (fun t => e ∈ P t)
  let R := A.filter (fun t => f ∈ P t)
  have hL := hfreq e he
  have hR := hfreq f hf
  have hu := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) : L ∪ R ⊆ A)
  have hc := card_union_add_card_inter L R
  have hi : 0 < (L ∩ R).card := by
    change 2 ≤ L.card at hL
    change 2 ≤ R.card at hR
    omega
  obtain ⟨t, ht⟩ := card_pos.mp hi
  obtain ⟨htL, htR⟩ := mem_inter.mp ht
  obtain ⟨htA, hte⟩ := mem_filter.mp htL
  exact hP t htA hte (mem_filter.mp htR).2 hef

end ManyLeaves.Literature.Simarova
