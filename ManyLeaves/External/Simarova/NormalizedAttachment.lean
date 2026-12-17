module

public import ManyLeaves.External.Simarova.GlobalAttachment
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.Simarova.PartialCover

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Section 4.3 after the local repairs. Partition the unreserved vertices
by their adjacency to the pairs and count the old contacts that become dead. -/
theorem attach_normalized {S : PartialCover G} {A B : Finset V}
    (hd : ∀ v, 6 ≤ G.degree v) (hAS : A ⊆ S.vertices)
    (hCA : Disjoint S.core A) (hSB : Disjoint S.vertices B)
    (hcardB : B.card = 2 * A.card)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a)
    (hcore : covered G S.core ⊆ S.vertices ∪ B)
    (hA : ∀ a ∈ A, G.neighborFinset a ⊆ S.vertices ∪ B) :
    let D := univ \ (S.vertices ∪ B)
    let E := D.filter fun e => 0 < (G.neighborFinset e ∩ B).card
    let R := (D \ E).filter fun r => 0 < (G.neighborFinset r ∩ E).card
    (∀ v ∈ D, 3 ≤ (G.neighborFinset v ∩ S.vertices).card) →
    (∀ r ∈ S.vertices, (G.neighborFinset r ∩ D).card ≤ 1) →
    (∀ b ∈ B, (G.neighborFinset b ∩ D).card ≤ 1) →
    (∀ e ∈ E, (G.neighborFinset e ∩ D).card ≤ 1) →
    (∀ r ∈ R, (G.neighborFinset r ∩ D).card ≤ 1) →
    ∃ T : PartialCover G, S.core ⊆ T.core ∧ S.vertices ∪ B ⊆ T.vertices ∧
      ∃ y z : ℕ, balance G S A B - (2 * (y : ℤ) + z) ≤ balance G T ∅ ∅ ∧
        3 * A.card + 4 * y + 5 * z ≤ Fintype.card V ∧ 2 * y + z ≤ 2 * A.card := by
  intro D E R ht hS hB hE hR
  let Y := E.filter fun v => 2 ≤ (G.neighborFinset v ∩ B).card
  let Z := E \ Y
  have hED : E ⊆ D := filter_subset _ _
  have hRD : R ⊆ D := (filter_subset _ _).trans sdiff_subset
  have hYE : Y ⊆ E := filter_subset _ _
  have hZE : Z ⊆ E := sdiff_subset
  have hYZ : Disjoint Y Z := disjoint_sdiff_self_right
  have hEeq : Y ∪ Z = E := union_sdiff_of_subset hYE
  have hER : Disjoint E R := disjoint_sdiff_self_right.mono_right (filter_subset _ _)
  have hSD : Disjoint S.vertices D := by
    rw [Finset.disjoint_left]
    exact fun v hv hvD => (mem_sdiff.mp hvD).2 (mem_union_left _ hv)
  have hBD : Disjoint B D := by
    rw [Finset.disjoint_left]
    exact fun v hv hvD => (mem_sdiff.mp hvD).2 (mem_union_right _ hv)
  have hEb (v : V) (hv : v ∈ E) : ∃ b ∈ B, G.Adj v b := by
    obtain ⟨b, hb⟩ := card_pos.mp (mem_filter.mp hv).2
    obtain ⟨ha, hbB⟩ := mem_inter.mp hb
    exact ⟨b, hbB, (G.mem_neighborFinset ..).mp ha⟩
  have hRe (v : V) (hv : v ∈ R) : ∃ e ∈ E, G.Adj v e := by
    obtain ⟨e, he⟩ := card_pos.mp (mem_filter.mp hv).2
    obtain ⟨ha, heE⟩ := mem_inter.mp he
    exact ⟨e, heE, (G.mem_neighborFinset ..).mp ha⟩
  have hZb (v : V) (hv : v ∈ Z) : (G.neighborFinset v ∩ B).card = 1 := by
    obtain ⟨hvE, hvY⟩ := mem_sdiff.mp hv
    have hp := (mem_filter.mp hvE).2
    have hlt : ¬ 2 ≤ (G.neighborFinset v ∩ B).card := fun h => hvY (mem_filter.mpr ⟨hvE, h⟩)
    omega
  have hRb (v : V) (hv : v ∈ R) : (G.neighborFinset v ∩ B).card = 0 := by
    have hvD := hRD hv
    have hvE := (mem_sdiff.mp (mem_filter.mp hv).1).2
    exact Nat.eq_zero_of_not_pos fun hp => hvE (mem_filter.mpr ⟨hvD, hp⟩)
  let contacts := fun v : V => G.neighborFinset v ∩ S.vertices
  have hdeg (v : V) : G.degree v =
      (contacts v).card + (G.neighborFinset v ∩ B).card + (G.neighborFinset v ∩ D).card := by
    have hpart : G.neighborFinset v =
        contacts v ∪ (G.neighborFinset v ∩ B) ∪ (G.neighborFinset v ∩ D) := by
      ext w
      by_cases hwS : w ∈ S.vertices <;> by_cases hwB : w ∈ B <;>
        simp [contacts, D, hwS, hwB]
    have hdisj₁ : Disjoint (contacts v) (G.neighborFinset v ∩ B) :=
      hSB.mono inter_subset_right inter_subset_right
    have hdisj₂ : Disjoint (contacts v ∪ (G.neighborFinset v ∩ B)) (G.neighborFinset v ∩ D) :=
      disjoint_union_left.mpr ⟨hSD.mono inter_subset_right inter_subset_right,
        hBD.mono inter_subset_right inter_subset_right⟩
    calc
      G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      _ = _ := by
        conv_lhs => rw [hpart, card_union_of_disjoint hdisj₂, card_union_of_disjoint hdisj₁]
  have hZc (v : V) (hv : v ∈ Z) : 4 ≤ (contacts v).card := by
    have := hd v
    have := hdeg v
    have := hZb v hv
    have := hE v (hZE hv)
    omega
  have hRc (v : V) (hv : v ∈ R) : 5 ≤ (contacts v).card := by
    have := hd v
    have := hdeg v
    have := hRb v hv
    have := hR v hv
    omega
  have hdisj : ((E ∪ R : Finset V) : Set V).PairwiseDisjoint contacts := by
    intro v hv w hw hvw
    change v ∈ E ∪ R at hv
    change w ∈ E ∪ R at hw
    have hsub := union_subset hED hRD
    change Disjoint (contacts v) (contacts w)
    rw [Finset.disjoint_left]
    intro r hrv hrw
    obtain ⟨hrv, hrS⟩ := mem_inter.mp hrv
    obtain ⟨hrw, _⟩ := mem_inter.mp hrw
    have hrV : v ∈ G.neighborFinset r ∩ D :=
      mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hrv).symm, hsub hv⟩
    have hrW : w ∈ G.neighborFinset r ∩ D :=
      mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hrw).symm, hsub hw⟩
    have htwo := card_le_card (insert_subset_iff.mpr ⟨hrV, singleton_subset_iff.mpr hrW⟩ :
      {v, w} ⊆ G.neighborFinset r ∩ D)
    rw [card_pair hvw] at htwo
    have := hS r hrS
    omega
  let W := (E ∪ R).biUnion contacts
  have hW : W ⊆ S.vertices \ (S.core ∪ A) := by
    intro w hw
    obtain ⟨v, hv, hwv⟩ := mem_biUnion.mp hw
    obtain ⟨ha, hwS⟩ := mem_inter.mp hwv
    have hvD := union_subset hED hRD hv
    have hwa := (G.mem_neighborFinset ..).mp ha
    refine mem_sdiff.mpr ⟨hwS, fun h => (mem_sdiff.mp hvD).2 ?_⟩
    rcases mem_union.mp h with hk | hA'
    · exact hcore ((mem_covered G).mpr (.inr ⟨w, hk, hwa.symm⟩))
    · exact hA w hA' ((G.mem_neighborFinset ..).mpr hwa.symm)
  have hWold : Disjoint (creditedLeaves G S A B) W := by
    rw [Finset.disjoint_left]
    intro w hw hwW
    obtain ⟨v, hv, hwv⟩ := mem_biUnion.mp hwW
    have hwa := (G.mem_neighborFinset ..).mp (mem_inter.mp hwv).1
    exact (mem_sdiff.mp (union_subset hED hRD hv)).2
      ((mem_creditedLeaves G).mp hw |>.2.2.2 ((G.mem_neighborFinset ..).mpr hwa.symm))
  have hWcard : 3 * Y.card + 4 * Z.card + 5 * R.card ≤ W.card := by
    change _ ≤ ((E ∪ R).biUnion contacts).card
    rw [card_biUnion hdisj, sum_union hER, ← hEeq, sum_union hYZ]
    have hy : 3 * Y.card ≤ ∑ v ∈ Y, (contacts v).card := by
      calc
        3 * Y.card = ∑ _v ∈ Y, (3 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => ht v (hED (hYE hv))
    have hz : 4 * Z.card ≤ ∑ v ∈ Z, (contacts v).card := by
      calc
        4 * Z.card = ∑ _v ∈ Z, (4 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum hZc
    have hr : 5 * R.card ≤ ∑ v ∈ R, (contacts v).card := by
      calc
        5 * R.card = ∑ _v ∈ R, (5 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum hRc
    omega
  have hclosed : ∀ v ∈ W ∪ (B ∪ E ∪ R),
      G.neighborFinset v ⊆ S.vertices ∪ (B ∪ E ∪ R) := by
    intro v hv w hw
    by_cases hwS : w ∈ S.vertices ∪ B
    · rw [← union_assoc, ← union_assoc]
      exact mem_union_left _ (mem_union_left _ hwS)
    have hwD : w ∈ D := mem_sdiff.mpr ⟨mem_univ w, hwS⟩
    have hvw := (G.mem_neighborFinset ..).mp hw
    have hwv : v ∈ G.neighborFinset w := (G.mem_neighborFinset ..).mpr hvw.symm
    have hnew : w ∈ E ∪ R := by
      rcases mem_union.mp hv with hvW | hvU
      · obtain ⟨u, hu, hvu⟩ := mem_biUnion.mp hvW
        obtain ⟨hvu, hvS⟩ := mem_inter.mp hvu
        have huD := union_subset hED hRD hu
        have hvu' := (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hvu).symm
        have heq : w = u := by
          by_contra hne
          have htwo := card_le_card (insert_subset_iff.mpr
            ⟨mem_inter.mpr ⟨hw, hwD⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hvu', huD⟩)⟩ :
            {w, u} ⊆ G.neighborFinset v ∩ D)
          rw [card_pair hne] at htwo
          have := hS v hvS
          omega
        exact heq ▸ hu
      rcases mem_union.mp hvU with hvBE | hvR
      · rcases mem_union.mp hvBE with hvB | hvE
        · exact mem_union_left R (mem_filter.mpr ⟨hwD, card_pos.mpr
            ⟨v, mem_inter.mpr ⟨hwv, hvB⟩⟩⟩)
        · by_cases hwE : w ∈ E
          · exact mem_union_left R hwE
          · exact mem_union_right E (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwD, hwE⟩,
              card_pos.mpr ⟨v, mem_inter.mpr ⟨hwv, hvE⟩⟩⟩)
      · obtain ⟨u, hu, hvu⟩ := hRe v hvR
        have huD := hED hu
        have heq : w = u := by
          by_contra hne
          have htwo := card_le_card (insert_subset_iff.mpr
            ⟨mem_inter.mpr ⟨hw, hwD⟩, singleton_subset_iff.mpr
              (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvu, huD⟩)⟩ :
            {w, u} ⊆ G.neighborFinset v ∩ D)
          rw [card_pair hne] at htwo
          have := hR v hvR
          omega
        exact mem_union_left R (heq ▸ hu)
    rcases mem_union.mp hnew with hwE | hwR
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ hwE))
    · exact mem_union_right _ (mem_union_right _ hwR)
  obtain ⟨T, hsub, hT, hbalance, hsize, hcount⟩ :=
    global_attachment_loss G hAS hCA hSB (hSD.mono_right (hYE.trans hED))
      (hSD.mono_right (hZE.trans hED)) (hSD.mono_right hRD)
      (hBD.mono_right (hYE.trans hED)) (hBD.mono_right (hZE.trans hED)) (hBD.mono_right hRD)
      hYZ (hER.mono_left hYE) (hER.mono_left hZE) hBA
      (by rwa [hEeq]) (by rwa [hEeq]) hcardB
      (by rw [hEeq]; exact fun b hb => (card_le_card (inter_subset_inter Subset.rfl hED)).trans (hB b hb))
      (fun v hv => (mem_filter.mp hv).2) (fun v hv => by rw [hZb v hv]) hW hWold hWcard
      (by rwa [hEeq])
  refine ⟨T, hsub, ?_, Y.card, Z.card, hbalance, hsize, hcount⟩
  rw [hT]
  exact union_subset subset_union_left (subset_union_left.trans (subset_union_left.trans subset_union_right))

end ManyLeaves.Literature.Simarova
