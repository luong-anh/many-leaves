module

public import ManyLeaves.External.Simarova.LocalRepair
public import ManyLeaves.External.Simarova.NormalizedAttachment
public import ManyLeaves.External.Simarova.AfterAttachment

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (touching mem_fresh)
open ManyLeaves.Literature.Simarova.PartialCover

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sections 4–5. Reserve disjoint pairs, exhaust the local repairs, then
complete the last attachment using the old contacts of the unreserved vertices. -/
theorem global_completion {C : Finset V} (hC : (G.induce (C : Set V)).Connected)
    (hd : ∀ v, 6 ≤ G.degree v)
    (ht : ∀ a ∉ covered G C, 3 ≤ (touching G C a).card)
    (hs : ∀ r ∈ covered G C, (fresh G C r).card ≤ 2) :
    ∃ K : Finset V, ∃ x y z : ℕ, (G.induce (K : Set V)).Connected ∧ covered G K = univ ∧
      credit G C - (2 * (y : ℤ) + z) ≤ credit G K ∧
      3 * x + 4 * y + 5 * z ≤ Fintype.card V ∧ 2 * y + z ≤ 2 * x := by
  classical
  obtain ⟨A₀, hA₀, hsize, hdisj, hsmall⟩ := exists_pair_packing G hs
  let B₀ := A₀.biUnion (fresh G C)
  let D₀ := univ \ (covered G C ∪ B₀)
  have hD₀ : Disjoint (covered G C) D₀ := by
    rw [Finset.disjoint_left]
    exact fun v hv hD => (mem_sdiff.mp hD).2 (mem_union_left _ hv)
  have hthree (v : V) (hv : v ∈ D₀) : 3 ≤ (touching G C v).card :=
    ht v (Finset.disjoint_left.mp hD₀.symm hv)
  have hone (r : V) (hr : r ∈ covered G C) : (G.neighborFinset r ∩ D₀).card ≤ 1 := by
    have he : G.neighborFinset r ∩ D₀ = fresh G C r \ B₀ := by
      ext v
      simp only [D₀, fresh, mem_inter, mem_sdiff, mem_univ, true_and, mem_union]
      tauto
    rw [he]
    by_cases hrA : r ∈ A₀
    · have hsub : fresh G C r ⊆ B₀ := subset_biUnion_of_mem _ hrA
      simp [sdiff_eq_empty_iff_subset.mpr hsub]
    · exact hsmall r hr hrA
  obtain ⟨S, A, hA, hCS, hSS, hCA, hSB, hcore, hD, hbalance, hsS, hsB, hsE, hsR⟩ :=
    normalize_reserved G hC hA₀ hsize hdisj hone hthree
  let B := A.biUnion (fresh G C)
  let D := univ \ (S.vertices ∪ B)
  let E := D.filter fun e => 0 < (G.neighborFinset e ∩ B).card
  let R := (D \ E).filter fun r => 0 < (G.neighborFinset r ∩ E).card
  have hAS : A ⊆ S.vertices := hA.trans (hA₀.trans hSS)
  have hcardB : B.card = 2 * A.card := by
    change (A.biUnion (fresh G C)).card = _
    have hpair (r : V) (hr : r ∈ A) := hsize r (hA hr)
    rw [card_biUnion (hdisj.subset (show (A : Set V) ⊆ A₀ from hA)), sum_const_nat hpair,
      Nat.mul_comm]
  have hBA (b : V) (hb : b ∈ B) : ∃ a ∈ A, G.Adj b a := by
    obtain ⟨a, ha, hba⟩ := mem_biUnion.mp hb
    exact ⟨a, ha, ((mem_fresh G).mp hba).1.symm⟩
  have hAclosed (a : V) (ha : a ∈ A) : G.neighborFinset a ⊆ S.vertices ∪ B := by
    intro v hv
    by_cases h : v ∈ covered G C
    · exact mem_union_left _ (hSS h)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, ha, mem_sdiff.mpr ⟨hv, h⟩⟩)
  have hDthree (v : V) (hv : v ∈ D) : 3 ≤ (G.neighborFinset v ∩ S.vertices).card :=
    (hthree v (hD hv)).trans (card_le_card (inter_subset_inter Subset.rfl hSS))
  have hfilter (T : Finset V) (v : V) :
      0 < (G.neighborFinset v ∩ T).card ↔ ∃ w ∈ T, G.Adj v w := by
    simp [card_pos, Finset.Nonempty, and_comm]
  have hEq : E = D.filter (fun v => ∃ w ∈ B, G.Adj v w) := by
    ext v
    simp only [E, mem_filter, hfilter]
  have hRq : R = (D \ D.filter (fun v => ∃ w ∈ B, G.Adj v w)).filter
      (fun v => ∃ w ∈ D.filter (fun v => ∃ w ∈ B, G.Adj v w), G.Adj v w) := by
    change (D \ E).filter (fun v => 0 < (G.neighborFinset v ∩ E).card) = _
    simp_rw [hfilter, hEq]
  have hsE' (e : V) (he : e ∈ E) : (G.neighborFinset e ∩ D).card ≤ 1 :=
    hsE e (hEq ▸ he)
  have hsR' (r : V) (hr : r ∈ R) : (G.neighborFinset r ∩ D).card ≤ 1 :=
    hsR r (hRq ▸ hr)
  obtain ⟨T, hST, hTB, y, z, hT, hz, hy⟩ :=
    attach_normalized G hd hAS hCA hSB hcardB hBA hcore hAclosed hDthree hsS hsB hsE' hsR'
  have hstart : covered G C ⊆ covered G T.core := covered_mono G (hCS.trans hST)
  have hrem (v : V) (hv : v ∉ covered G T.core) : v ∈ D₀ := by
    apply hD
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => hv (T.covered_subset (hTB h))⟩
  have hboundary (r : V) (hr : r ∈ covered G C) : (fresh G C r ∩ D₀).card ≤ 1 := by
    have hsub : fresh G C r ∩ D₀ ⊆ G.neighborFinset r ∩ D₀ :=
      inter_subset_inter sdiff_subset Subset.rfl
    exact (card_le_card hsub).trans (hone r hr)
  obtain ⟨K, hTK, hK, hcredit⟩ :=
    finish_after_attachment G hd hstart hrem hthree hboundary
  have hclose := balance_le_credit G T
  exact ⟨K, A.card, y, z, hTK.connected T.connected, hK, by omega, hz, hy⟩

end ManyLeaves.Literature.Simarova
