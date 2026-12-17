module

public import ManyLeaves.External.Simarova.Expansion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (Expands touching mem_touching touching_partition mem_fresh
  touching_disjoint_dead dead_of_fresh_subset singleton_cover card_insert_expanded)

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem touching_pairwise_disjoint {C U : Finset V}
    (hU : ∀ v ∈ U, v ∉ covered G C)
    (hs : ∀ r ∈ covered G C, (fresh G C r).card ≤ 1) :
    (U : Set V).PairwiseDisjoint (touching G C) := by
  intro a ha b hb hab
  change Disjoint (touching G C a) (touching G C b)
  rw [Finset.disjoint_left]
  intro r hr hr'
  obtain ⟨har,hrC⟩ := (mem_touching G).mp hr
  obtain ⟨hbr,_⟩ := (mem_touching G).mp hr'
  have h := (fresh_singleton G har.symm (hU a ha) (hs r hrC))
  have hmem := (mem_fresh G).mpr ⟨hbr.symm,hU b hb⟩
  exact hab (mem_singleton.mp (h ▸ hmem)).symm

private theorem touching_union_gain {C D U : Finset V} {r : V}
    (hex : Expands G C D) (hU : ∀ v ∈ U, v ∉ covered G C ∧ v ∈ covered G D)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hcore : ∀ w ∈ covered G C, w ∈ D → w ∈ C ∨ w = r)
    (B : Finset V) (hB : B ⊆ dead G D) (hBout : Disjoint (covered G C) B) :
    (dead G C).card + (∑ v ∈ U, (touching G C v).card) + B.card ≤
      (dead G D).card + 1 := by
  let A := U.biUnion (touching G C)
  have hA : A.card = ∑ v ∈ U, (touching G C v).card :=
    card_biUnion (touching_pairwise_disjoint G (fun v hv => (hU v hv).1) hs)
  have hnew : A.erase r ⊆ dead G D := by
    intro w hw
    obtain ⟨hwr,hw⟩ := mem_erase.mp hw
    obtain ⟨v,hv,hwv⟩ := mem_biUnion.mp hw
    have hwC := ((mem_touching G).mp hwv).2
    apply hex.touching_dead (hU v hv).1 (hU v hv).2 hs
    refine mem_sdiff.mpr ⟨hwv,fun hwD => ?_⟩
    rcases hcore w hwC hwD with h | h
    · exact GriggsWu.fresh_not_core G ((mem_fresh G).mpr
        ⟨((mem_touching G).mp hwv).1.symm,(hU v hv).1⟩) h
    · exact hwr h
  have hdisj : Disjoint (dead G C) (A.erase r) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨v,hv,hwv⟩ := mem_biUnion.mp (mem_of_mem_erase hw')
    exact Finset.disjoint_left.mp (touching_disjoint_dead G (hU v hv).1) hw hwv
  have hOld : dead G C ⊆ covered G C :=
    fun _ hw => (mem_sdiff.mp (mem_filter.mp hw).1).1
  have hAold : A.erase r ⊆ covered G C := by
    intro w hw
    obtain ⟨v,_,hwv⟩ := mem_biUnion.mp (mem_of_mem_erase hw)
    exact ((mem_touching G).mp hwv).2
  have hcount := hex.dead_count (union_subset hnew hB)
    (disjoint_union_right.mpr ⟨hdisj,hBout.mono_left hOld⟩)
  rw [card_union_of_disjoint (hBout.mono_left hAold)] at hcount
  have herase := pred_card_le_card_erase (s := A) (a := r)
  omega

/-- Simarova, Section 5. If every outside vertex touches the covered set,
and each covered vertex has at most one outside neighbor, the most connected
outside vertex supplies a potential-preserving star. -/
theorem single_contact_progress {C : Finset V} (hd : ∀ v, 6 ≤ G.degree v)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (ht : ∀ v ∉ covered G C, 0 < (touching G C v).card)
    (hn : covered G C ≠ univ) : Progress G C := by
  by_contra hno
  let T := univ \ covered G C
  have hne : T.Nonempty := by
    by_contra! he
    exact hn (by simpa [T, ← ne_empty_iff_nonempty, sdiff_eq_empty_iff_subset] using he)
  obtain ⟨a,ha,hamax⟩ := exists_max_image T (fun v => (fresh G C v).card) hne
  have haC : a ∉ covered G C := (mem_sdiff.mp ha).2
  obtain ⟨r,hr⟩ := card_pos.mp (ht a haC)
  obtain ⟨har,hrC⟩ := (mem_touching G).mp hr
  have hara := (mem_fresh G).mpr ⟨har.symm,haC⟩
  have hrOne := fresh_singleton G har.symm haC (hs r hrC)
  have hrp := card_pos.mpr ⟨a,hara⟩
  let k := (fresh G C a).card
  have hk : k ≤ 3 := outside_degree_le_three G hd hno haC (ht a haC)
  have htouch (v : V) (hv : v ∉ covered G C) : 6 - k ≤ (touching G C v).card := by
    have := hamax v (mem_sdiff.mpr ⟨mem_univ _,hv⟩)
    have := touching_partition G C v
    have := hd v
    omega
  let U := insert a (fresh G C a)
  have hU C' (hcov : covered G C' = covered G C ∪ U) :
      ∀ v ∈ U, v ∉ covered G C ∧ v ∈ covered G C' := by
    intro v hv
    refine ⟨?_,by rw [hcov]; exact mem_union_right _ hv⟩
    rcases mem_insert.mp hv with rfl | hv
    · exact haC
    · exact ((mem_fresh G).mp hv).2
  have hUcard : U.card = k + 1 :=
    card_insert_of_notMem fun h => ((mem_fresh G).mp h).1.ne rfl
  have hsum : U.card * (6 - k) ≤ ∑ v ∈ U, (touching G C v).card := by
    have hconst : (∑ _v ∈ U, (6 - k)) = U.card * (6 - k) :=
      sum_const_nat fun _ _ => rfl
    rw [← hconst]
    exact sum_le_sum fun v hv => htouch v (by
      rcases mem_insert.mp hv with rfl | hv
      · exact haC
      · exact ((mem_fresh G).mp hv).2)
  by_cases hz : k = 0
  · have hzero : fresh G C a = ∅ := card_eq_zero.mp hz
    have hcov : covered G (insert r C) = covered G C ∪ U := by
      rw [covered_expand G hrC, hrOne]
      simp [U,hzero]
    have hex := (Expands.refl (G := G) C).step hrC hrp
    have hg := touching_union_gain G hex (hU _ hcov) hs (fun w _ hw =>
      (mem_insert.mp hw).symm) ∅ (empty_subset _) (disjoint_empty_right _)
    have hn' := covered_card_expand G hrC
    rw [hrOne, card_singleton] at hn'
    have hc' := card_insert_expanded G hrp
    rw [hUcard, hz] at hsum
    exact hno (progress_of_counts G hex (n := 1) (k := 1) (m := 5) (by decide)
      hn'.ge hc'.le (by omega) (by decide))
  have hap : 0 < (fresh G (insert r C) a).card := by
    rw [GriggsWu.fresh_expand G hrC, hrOne, sdiff_singleton_eq_erase,
      erase_eq_of_notMem (fun h => ((mem_fresh G).mp h).1.ne rfl)]
    exact Nat.pos_of_ne_zero hz
  let D := insert a (insert r C)
  obtain ⟨hex,hcore,hcovcard⟩ := outside_star_counts G hrC hara hap
  change Expands G C D at hex
  rw [hrOne, singleton_union] at hcovcard
  change (covered G D).card = (covered G C).card + U.card at hcovcard
  rw [hUcard] at hcovcard
  have hcov : covered G D = covered G C ∪ U := by
    rw [outside_star_cover G hrC hara, hrOne, singleton_union]
  have hcore' (w : V) (hw : w ∈ covered G C) (hwD : w ∈ D) : w ∈ C ∨ w = r := by
    rcases mem_insert.mp hwD with rfl | hwD
    · exact (haC hw).elim
    · exact (mem_insert.mp hwD).symm
  by_cases hone : k = 1
  · obtain ⟨b,hb⟩ := card_eq_one.mp hone
    have hbU : b ∈ U := mem_insert_of_mem (hb.symm ▸ mem_singleton_self b)
    have hbD := (hU D hcov b hbU).2
    have hbC := (hU D hcov b hbU).1
    have hab := ((mem_fresh G).mp (hb.symm ▸ mem_singleton_self b)).1
    have hba : fresh G C b = {a} := fresh_singleton G hab.symm haC (hamax b
      (mem_sdiff.mpr ⟨mem_univ _,hbC⟩) |>.trans_eq hone)
    have hdead : b ∈ dead G D := by
      refine dead_of_fresh_subset G hex.core_subset hbD ?_ ?_
      · intro h
        rcases mem_insert.mp h with h | h
        · exact hab.ne h.symm
        · rcases mem_insert.mp h with rfl | h
          · exact hbC hrC
          · exact hbC (sub_covered G C h)
      · rw [hba]
        exact singleton_subset_iff.mpr (sub_covered G D (mem_insert_self _ _))
    have hgain := touching_union_gain G hex (hU D hcov) hs hcore' {b}
      (singleton_subset_iff.mpr hdead) (disjoint_singleton_right.mpr hbC)
    rw [card_singleton] at hgain
    rw [hUcard, hone] at hsum
    rw [hone] at hcovcard
    exact hno (progress_of_counts G hex (n := 2) (k := 2) (m := 10)
      (by decide) (by omega) hcore.le (by omega) (by decide))
  have hgain := touching_union_gain G hex (hU D hcov) hs hcore' ∅ (empty_subset _)
    (disjoint_empty_right _)
  rcases show k = 2 ∨ k = 3 by omega with h | h
  · rw [hUcard, h] at hsum
    rw [h] at hcovcard
    exact hno (progress_of_counts G hex (n := 3) (k := 2) (m := 11)
      (by decide) (by omega) hcore.le (by omega) (by decide))
  · rw [hUcard, h] at hsum
    rw [h] at hcovcard
    exact hno (progress_of_counts G hex (n := 4) (k := 2) (m := 11)
      (by decide) (by omega) hcore.le (by omega) (by decide))

end ManyLeaves.Literature.Simarova
