module

public import ManyLeaves.External.Simarova.SelectiveExpansion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem connected_union_of_subset_covered {C T : Finset V}
    (hC : (G.induce (C : Set V)).Connected) (hT : T ⊆ covered G C) :
    (G.induce ((C ∪ T : Finset V) : Set V)).Connected := by
  induction T using Finset.induction_on with
  | empty => rwa [union_empty]
  | @insert x T hxT ih =>
    have hsub : T ⊆ insert x T := subset_insert x T
    have hc : (G.induce ((C ∪ T : Finset V) : Set V)).Connected :=
      ih (fun v hv => hT (hsub hv))
    have hx : x ∈ covered G (C ∪ T) :=
      covered_mono G subset_union_left (hT (mem_insert_self x T))
    have hcx := connected_expand G hc hx
    have heq : C ∪ insert x T = insert x (C ∪ T) := by
      ext v
      simp only [mem_union, mem_insert]
      tauto
    rw [heq]
    exact hcx

/-- Simarova, Section 4.3. Attaching `B` to `A`, `E` to `B`, and `R` to `E`
extends the connected core while adding at most one representative from each
of `E` and `R` and preserving the boundary control on `S`. -/
theorem global_attachment_core {K S A B E R : Finset V}
    (hK : (G.induce (K : Set V)).Connected)
    (hAS : A ⊆ S) (hSK : S ⊆ covered G K)
    (hSB : Disjoint S B) (hSE : Disjoint S E)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a)
    (hEB : ∀ e ∈ E, ∃ b ∈ B, G.Adj e b)
    (hRE : ∀ r ∈ R, ∃ e ∈ E, G.Adj r e) :
    ∃ K' : Finset V, (G.induce (K' : Set V)).Connected ∧ K ∪ A ⊆ K' ∧
      K' ⊆ K ∪ A ∪ B ∪ E ∧ S ∪ B ∪ E ∪ R ⊆ covered G K' ∧
      K'.card ≤ K.card + A.card + E.card + R.card ∧ K' ∩ S ⊆ K ∪ A := by
  classical
  let p : V → V := fun e => if he : e ∈ E then Classical.choose (hEB e he) else e
  let q : V → V := fun r => if hr : r ∈ R then Classical.choose (hRE r hr) else r
  have hp_mem {e : V} (he : e ∈ E) : p e ∈ B := by
    simp only [p, dite_eq_left he]
    exact (Classical.choose_spec (hEB e he)).1
  have hp_adj {e : V} (he : e ∈ E) : G.Adj e (p e) := by
    simp only [p, dite_eq_left he]
    exact (Classical.choose_spec (hEB e he)).2
  have hq_mem {r : V} (hr : r ∈ R) : q r ∈ E := by
    simp only [q, dite_eq_left hr]
    exact (Classical.choose_spec (hRE r hr)).1
  have hq_adj {r : V} (hr : r ∈ R) : G.Adj r (q r) := by
    simp only [q, dite_eq_left hr]
    exact (Classical.choose_spec (hRE r hr)).2
  let P := E.image p
  let Q := R.image q
  let K' := K ∪ A ∪ P ∪ Q
  have hK1 : (G.induce ((K ∪ A : Finset V) : Set V)).Connected :=
    connected_union_of_subset_covered G hK (hAS.trans hSK)
  have hBcov : B ⊆ covered G (K ∪ A) := by
    intro b hb
    obtain ⟨a, ha, hba⟩ := hBA b hb
    exact (mem_covered G).mpr (.inr ⟨a, mem_union_right K ha, hba.symm⟩)
  have hK2 : (G.induce ((K ∪ A ∪ P : Finset V) : Set V)).Connected := by
    refine connected_union_of_subset_covered G hK1 ?_
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact hBcov (hp_mem he)
  have hEcov : E ⊆ covered G (K ∪ A ∪ P) := by
    intro e he
    have hpP : p e ∈ K ∪ A ∪ P := by
      refine mem_union_right _ ?_
      exact mem_image_of_mem p he
    exact (mem_covered G).mpr (.inr ⟨p e, hpP, (hp_adj he).symm⟩)
  have hK'conn : (G.induce (K' : Set V)).Connected := by
    change (G.induce ((K ∪ A ∪ P ∪ Q : Finset V) : Set V)).Connected
    refine connected_union_of_subset_covered G hK2 ?_
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    exact hEcov (hq_mem hr)
  have hKsub : K ⊆ K' := by
    intro x hx
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ hx))
  have hPsub : P ⊆ B := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact hp_mem he
  have hQsub : Q ⊆ E := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    exact hq_mem hr
  have hK'sub : K' ⊆ K ∪ A ∪ B ∪ E := by
    intro x hx
    simp only [K', mem_union] at hx ⊢
    rcases hx with ((hx | hx) | hx) | hx
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr (hPsub hx))
    · exact Or.inr (hQsub hx)
  have hKA : K ∪ A ⊆ K' := subset_union_left.trans subset_union_left
  have hKAP : K ∪ A ∪ P ⊆ K' := subset_union_left
  have hRcov : R ⊆ covered G K' := by
    intro r hr
    have hq : q r ∈ K' := mem_union_right _ (mem_image_of_mem q hr)
    exact (mem_covered G).mpr (.inr ⟨q r, hq, (hq_adj hr).symm⟩)
  have hSC : S ∪ B ∪ E ∪ R ⊆ covered G K' :=
    union_subset (union_subset (union_subset (hSK.trans (covered_mono G hKsub))
      (hBcov.trans (covered_mono G hKA))) (hEcov.trans (covered_mono G hKAP))) hRcov
  have hcardP : P.card ≤ E.card := by
    simpa [P] using Finset.card_image_le (s := E) (f := p)
  have hcardQ : Q.card ≤ R.card := by
    simpa [Q] using Finset.card_image_le (s := R) (f := q)
  have hcard : K'.card ≤ K.card + A.card + E.card + R.card := by
    calc
      K'.card ≤ (K ∪ A ∪ P).card + Q.card := card_union_le _ _
      _ ≤ (K ∪ A).card + P.card + Q.card := by
        have := card_union_le (K ∪ A) P
        omega
      _ ≤ K.card + A.card + E.card + R.card := by
        have hKA := card_union_le K A
        omega
  have hinter : K' ∩ S ⊆ K ∪ A := by
    intro x hx
    obtain ⟨hxK', hxS⟩ := mem_inter.mp hx
    simp only [K', mem_union] at hxK'
    rcases hxK' with ((hx | hx) | hx) | hx
    · exact mem_union_left A hx
    · exact mem_union_right K hx
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hx
      exact (Finset.disjoint_left.mp hSB hxS (hp_mem he)).elim
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      exact (Finset.disjoint_left.mp hSE hxS (hq_mem hr)).elim
  exact ⟨K', hK'conn, hKA, hK'sub, hSC, hcard, hinter⟩

open PartialCover

private theorem reserved_neighbor_disjoint {B E : Finset V}
    (hB : ∀ b ∈ B, (G.neighborFinset b ∩ E).card ≤ 1) :
    (E : Set V).PairwiseDisjoint (fun e => G.neighborFinset e ∩ B) := by
  intro e he f hf hne
  change e ∈ E at he
  change f ∈ E at hf
  change Disjoint (G.neighborFinset e ∩ B) (G.neighborFinset f ∩ B)
  rw [Finset.disjoint_left]
  intro b hbe hbf
  obtain ⟨hbe, hb⟩ := mem_inter.mp hbe
  have hbf := (mem_inter.mp hbf).1
  have hsub : {e, f} ⊆ G.neighborFinset b ∩ E := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hbe).symm, he⟩,
      mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hbf).symm, hf⟩⟩
  have hcard := card_le_card hsub
  rw [card_pair hne] at hcard
  exact (Nat.not_succ_le_self 1) (hcard.trans (hB b hb))

/-- The reserved pair vertices can supply at most one edge each to the
attachment vertices. Count those edges at the attachment vertices. -/
theorem reserved_incidence_count {A B Y Z : Finset V}
    (hcardB : B.card = 2 * A.card)
    (hYZ : Disjoint Y Z)
    (hB : ∀ b ∈ B, (G.neighborFinset b ∩ (Y ∪ Z)).card ≤ 1)
    (hY : ∀ e ∈ Y, 2 ≤ (G.neighborFinset e ∩ B).card)
    (hZ : ∀ e ∈ Z, 1 ≤ (G.neighborFinset e ∩ B).card) :
    2 * Y.card + Z.card ≤ 2 * A.card := by
  let f := fun e : V => G.neighborFinset e ∩ B
  have hsub : (Y ∪ Z).biUnion f ⊆ B := by
    intro b hb
    obtain ⟨e, _, hbe⟩ := mem_biUnion.mp hb
    exact (mem_inter.mp hbe).2
  have hc := card_le_card hsub
  rw [card_biUnion (reserved_neighbor_disjoint G hB), sum_union hYZ] at hc
  have hy : 2 * Y.card ≤ ∑ e ∈ Y, (f e).card := by
    rw [Nat.mul_comm, ← sum_const_nat (by intros; rfl : ∀ e ∈ Y, (2 : ℕ) = 2)]
    exact sum_le_sum hY
  have hz : Z.card ≤ ∑ e ∈ Z, (f e).card := by
    calc
      Z.card = ∑ _e ∈ Z, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum hZ
  dsimp [f] at hy hz
  omega

/-- The loss calculation in Section 4.3. The old contacts credited by the
attachment supply $3|Y| + 4|Z| + 5|R|$ leaves. New leaves are dead because
the attachment has no neighbors among the remaining vertices. -/
theorem global_attachment_loss {S : PartialCover G} {A B Y Z R W : Finset V}
    (hAS : A ⊆ S.vertices) (hCA : Disjoint S.core A)
    (hSB : Disjoint S.vertices B) (hSY : Disjoint S.vertices Y)
    (hSZ : Disjoint S.vertices Z) (hSR : Disjoint S.vertices R)
    (hBY : Disjoint B Y) (hBZ : Disjoint B Z) (hBR : Disjoint B R)
    (hYZ : Disjoint Y Z) (hYR : Disjoint Y R) (hZR : Disjoint Z R)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a)
    (hEB : ∀ e ∈ Y ∪ Z, ∃ b ∈ B, G.Adj e b)
    (hRE : ∀ r ∈ R, ∃ e ∈ Y ∪ Z, G.Adj r e)
    (hcardB : B.card = 2 * A.card)
    (hB : ∀ b ∈ B, (G.neighborFinset b ∩ (Y ∪ Z)).card ≤ 1)
    (hY : ∀ e ∈ Y, 2 ≤ (G.neighborFinset e ∩ B).card)
    (hZ : ∀ e ∈ Z, 1 ≤ (G.neighborFinset e ∩ B).card)
    (hW : W ⊆ S.vertices \ (S.core ∪ A))
    (hWold : Disjoint (creditedLeaves G S A B) W)
    (hWcard : 3 * Y.card + 4 * Z.card + 5 * R.card ≤ W.card)
    (hclosed : ∀ v ∈ W ∪ (B ∪ (Y ∪ Z) ∪ R),
      G.neighborFinset v ⊆ S.vertices ∪ (B ∪ (Y ∪ Z) ∪ R)) :
    ∃ T : PartialCover G, S.core ⊆ T.core ∧
      T.vertices = S.vertices ∪ (B ∪ (Y ∪ Z) ∪ R) ∧
      balance G S A B - (2 * (Y.card : ℤ) + Z.card) ≤ balance G T ∅ ∅ ∧
      3 * A.card + 4 * Y.card + 5 * Z.card ≤ Fintype.card V ∧
      2 * Y.card + Z.card ≤ 2 * A.card := by
  let E := Y ∪ Z
  let U := B ∪ E ∪ R
  have hSE : Disjoint S.vertices E := disjoint_union_right.mpr ⟨hSY, hSZ⟩
  obtain ⟨K, hconn, hKA, hKU, hcover, hcardK, hinter⟩ :=
    global_attachment_core G S.connected hAS S.covered_subset hSB hSE hBA hEB hRE
  have hKS : K ⊆ S.vertices ∪ U := by
    have hs : S.core ∪ A ⊆ S.vertices := union_subset S.core_subset hAS
    intro v hv
    rcases mem_union.mp (hKU hv) with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · exact mem_union_left _ (hs hv)
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ hv))
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ hv))
  let T : PartialCover G := ⟨K, S.vertices ∪ U, hconn, hKS, by
    simpa only [U, union_assoc] using hcover⟩
  have hSU : Disjoint S.vertices U := disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨hSB, hSE⟩, hSR⟩
  have hEcard : E.card = Y.card + Z.card := card_union_of_disjoint hYZ
  have hUcard : U.card = B.card + Y.card + Z.card + R.card := by
    have hBE : Disjoint B E := disjoint_union_right.mpr ⟨hBY, hBZ⟩
    have hER : Disjoint E R := disjoint_union_left.mpr ⟨hYR, hZR⟩
    change (B ∪ E ∪ R).card = _
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hBR, hER⟩),
      card_union_of_disjoint hBE, hEcard]
    omega
  have hSsub : S.vertices ⊆ T.vertices := subset_union_left
  have hBsub : S.vertices ∪ B ⊆ T.vertices ∪ ∅ := by
    rw [union_empty]
    exact union_subset hSsub (subset_union_left.trans (subset_union_left.trans subset_union_right))
  have hold := creditedLeaves_mono G hSsub (empty_subset A) hBsub (by
    rw [Finset.disjoint_left]
    intro v hv hvK
    obtain ⟨hvS, hvC, hvA, _⟩ := (mem_creditedLeaves G).mp hv
    exact (mem_union.mp (hinter (mem_inter.mpr ⟨hvK, hvS⟩))).elim hvC hvA)
  let N := U \ K
  have hN : N ⊆ creditedLeaves G T ∅ ∅ := by
    intro v hv
    obtain ⟨hvU, hvK⟩ := mem_sdiff.mp hv
    exact (mem_creditedLeaves G).mpr ⟨mem_union_right _ hvU, hvK, notMem_empty v,
      (hclosed v (mem_union_right W hvU)).trans subset_union_left⟩
  have hNW : Disjoint N W := hSU.symm.mono
    sdiff_subset (hW.trans sdiff_subset)
  have hWT : W ⊆ creditedLeaves G T ∅ ∅ := by
    intro v hv
    obtain ⟨hvS, hvCA⟩ := mem_sdiff.mp (hW hv)
    exact (mem_creditedLeaves G).mpr ⟨hSsub hvS,
      fun hvK => hvCA (hinter (mem_inter.mpr ⟨hvK, hvS⟩)), notMem_empty v,
      (hclosed v (mem_union_left U hv)).trans subset_union_left⟩
  have hNold : Disjoint (creditedLeaves G S A B) N := hSU.mono
    (fun v hv => ((mem_creditedLeaves G).mp hv).1) sdiff_subset
  have hNcard : B.card ≤ N.card := by
    have hKUcard : (U ∩ K).card ≤ E.card + R.card := by
      have hdisj : Disjoint (U ∩ K) (S.core ∪ A) :=
        hSU.symm.mono inter_subset_left (union_subset S.core_subset hAS)
      have hsum := card_union_of_disjoint (s := U ∩ K) hdisj
      have hsub : (U ∩ K) ∪ (S.core ∪ A) ⊆ K := union_subset inter_subset_right hKA
      have hle := card_le_card hsub
      rw [hsum, card_union_of_disjoint hCA] at hle
      omega
    have hsum := card_sdiff_add_card_inter U K
    change B.card ≤ (U \ K).card
    omega
  have hTcard : T.vertices.card = S.vertices.card + U.card := card_union_of_disjoint hSU
  have hg := balance_gain G hold (union_subset hN hWT)
    (disjoint_union_right.mpr ⟨hNold, hWold⟩) hTcard.ge (show T.core.card ≤ S.core.card + (A.card + E.card + R.card) by
      change K.card ≤ _
      omega)
  rw [card_union_of_disjoint hNW] at hg
  have hcardA : A.card + B.card + Y.card + Z.card + W.card ≤ Fintype.card V := by
    have hAW : Disjoint A W := by
      rw [Finset.disjoint_left]
      intro v hvA hvW
      exact (mem_sdiff.mp (hW hvW)).2 (mem_union_right _ hvA)
    have hsub : A ∪ W ⊆ S.vertices := union_subset hAS (hW.trans sdiff_subset)
    have hcard := card_le_univ ((A ∪ W) ∪ U)
    rw [card_union_of_disjoint (hSU.mono_left hsub), card_union_of_disjoint hAW] at hcard
    omega
  refine ⟨T, subset_union_left.trans hKA, rfl, ?_, by omega, reserved_incidence_count G hcardB hYZ hB hY hZ⟩
  rw [hEcard] at hg hcardK
  omega

end ManyLeaves.Literature.Simarova
