module

public import ManyLeaves.External.GriggsWu.PairChain

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Griggs–Wu, Lemma 3, case 2 and Lemma 4. Expanding one triple gives
the first pair of the chain and leaves the other pair as the target. -/
theorem one_common_progress {C : Finset V} {u : V}
    (hd : ∀ w, 5 ≤ G.degree w)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    (hov : ThreeContactOverlap G C u 1) : Progress G C := by
  by_contra hn
  obtain ⟨r, _, x, y, hxy, _, _, _, _, he, _, hcov, hb, hfx, hfy, hno, hxdeg, hydeg, hi⟩ := hov
  let D := insert u (insert r C)
  let X := fresh G D x
  let Y := fresh G D y
  change X.card = 3 at hfx
  change Y.card = 3 at hfy
  change (X ∩ Y).card = 1 at hi
  obtain ⟨c, hI⟩ := card_eq_one.mp hi
  have hxcard := card_sdiff_add_card_inter X Y
  have hycard := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at hycard
  obtain ⟨a, b, hab, hA⟩ := card_eq_two.mp (show (X \ Y).card = 2 by omega)
  obtain ⟨d, e, hde, hB⟩ := card_eq_two.mp (show (Y \ X).card = 2 by omega)
  have ha : a ∈ X \ Y := by simp [hA]
  have hb' : b ∈ X \ Y := by simp [hA]
  have hd' : d ∈ Y \ X := by simp [hB]
  have he' : e ∈ Y \ X := by simp [hB]
  have hc : c ∈ X ∩ Y := by simp [hI]
  have hX : X = {a, b, c} := by
    rw [← sdiff_union_inter X Y, hA, hI]
    ext w
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have hY : Y = {d, e, c} := by
    rw [← sdiff_union_inter Y X, inter_comm Y X, hB, hI]
    ext w
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have hac : a ≠ c := fun h => (mem_sdiff.mp ha).2 (h ▸ (mem_inter.mp hc).2)
  have hbc : b ≠ c := fun h => (mem_sdiff.mp hb').2 (h ▸ (mem_inter.mp hc).2)
  have hdc : d ≠ c := fun h => (mem_sdiff.mp hd').2 (h ▸ (mem_inter.mp hc).1)
  have hec : e ≠ c := fun h => (mem_sdiff.mp he').2 (h ▸ (mem_inter.mp hc).1)
  have hxD : x ∈ covered G D := by simp [D, hcov]
  have hyD : y ∈ covered G D := by simp [D, hcov]
  have hpos : 0 < X.card := by omega
  let E := insert x D
  have heE : Expands G C E := he.step hxD hpos
  have hgain := he.step_gain hxD hpos
  change credit G D + 3 * X.card - 7 ≤ credit G E at hgain
  change credit G C - 3 ≤ credit G D at hb
  have hBudget : credit G C - 1 ≤ credit G E := by omega
  have hcovE : covered G E = covered G D ∪ X := covered_expand G hxD
  have hyE : y ∈ covered G E := by simp [hcovE, hyD]
  have hxE : x ∈ covered G E := by simp [hcovE, hxD]
  have haE : a ∈ covered G E := by simp [hcovE, hX]
  have hbE : b ∈ covered G E := by simp [hcovE, hX]
  have hcE : c ∈ covered G E := by simp [hcovE, hX]
  have hyF : fresh G E y = {d, e} := by
    rw [fresh_expand G hxD]
    change Y \ X = {d, e}
    exact hB
  have hXold {w : V} (hw : w ∈ X) : w ∉ covered G C :=
    fun h => ((mem_fresh G).mp hw).2 (he.cover_subset h)
  have ht : ∀ w ∈ X \ Y, (fresh G E w).card = 2 := by
    intro w hw
    obtain ⟨hwX, hwY⟩ := mem_sdiff.mp hw
    have hwCov : w ∈ covered G E := hcovE.symm ▸ mem_union_right _ hwX
    have hwD := ((mem_fresh G).mp hwX).2
    have hle := fresh_le_two_of_no_progress G hn heE (by omega) hwCov
    have hwOld := hno w (mem_union_left _ hwX)
    have hsub : touching G E w ⊆ (insert x X).erase w := by
      intro v hv
      obtain ⟨hAdj, hvc⟩ := (mem_touching G).mp hv
      rw [hcovE, mem_union] at hvc
      refine mem_erase.mpr ⟨hAdj.ne.symm, ?_⟩
      rcases hvc with hvD | hvX
      · have hvT := (mem_touching G).mpr ⟨hAdj, hvD⟩
        have hlocal := touching_subset_of_layer G hcov (show u ∈ D by simp [D]) hwD hwOld hvT
        rcases mem_insert.mp hlocal with hvx | hvy
        · exact mem_insert.mpr (.inl hvx)
        · have hv : v = y := mem_singleton.mp hvy
          exact (hwY ((mem_fresh G).mpr ⟨hv ▸ hAdj.symm, hwD⟩)).elim
      · exact mem_insert_of_mem hvX
    have hle' := card_le_card hsub
    rw [card_erase_of_mem (mem_insert_of_mem hwX), card_insert_of_notMem] at hle'
    · have hpart := touching_partition G E w
      have hdeg := hd w
      omega
    · exact fun h => G.irrefl ((mem_fresh G).mp h).1
  have habc : G.Adj a c ∧ G.Adj b c := by
    refine ⟨?_, ?_⟩
    · exact (hxdeg a (mem_sdiff.mp ha).1).2.2 (.inl (mem_sdiff.mp ha).2)
        c (mem_inter.mp hc).1 hac.symm
    · exact (hxdeg b (mem_sdiff.mp hb').1).2.2 (.inl (mem_sdiff.mp hb').2)
        c (mem_inter.mp hc).1 hbc.symm
  have hcde : G.Adj d c ∧ G.Adj e c := by
    refine ⟨?_, ?_⟩
    · exact (hydeg d (mem_sdiff.mp hd').1).2.2 (.inl (mem_sdiff.mp hd').2)
        c (mem_inter.mp hc).2 hdc.symm
    · exact (hydeg e (mem_sdiff.mp he').1).2.2 (.inl (mem_sdiff.mp he').2)
        c (mem_inter.mp hc).2 hec.symm
  have hcF : fresh G E c = {d, e} := by
    have hsub : ({d, e} : Finset V) ⊆ fresh G E c := by
      have hdE := ((mem_fresh G).mp (show d ∈ fresh G E y by simp [hyF])).2
      have heE := ((mem_fresh G).mp (show e ∈ fresh G E y by simp [hyF])).2
      simp [insert_subset_iff, mem_fresh, hcde.1.symm, hcde.2.symm, hdE, heE]
    have hTouch : ({x, y, a, b} : Finset V) ⊆ touching G E c := by
      simp [insert_subset_iff, mem_touching, hxE, hyE, haE, hbE, habc.1.symm, habc.2.symm,
        ((mem_fresh G).mp (mem_inter.mp hc).1).1.symm,
        ((mem_fresh G).mp (mem_inter.mp hc).2).1.symm]
    have hxa : x ≠ a := fun h => ((mem_fresh G).mp (mem_sdiff.mp ha).1).2 (h ▸ hxD)
    have hxb : x ≠ b := fun h => ((mem_fresh G).mp (mem_sdiff.mp hb').1).2 (h ▸ hxD)
    have hya : y ≠ a := fun h => ((mem_fresh G).mp (mem_sdiff.mp ha).1).2 (h ▸ hyD)
    have hyb : y ≠ b := fun h => ((mem_fresh G).mp (mem_sdiff.mp hb').1).2 (h ▸ hyD)
    have hCard : ({x, y, a, b} : Finset V).card = 4 := by simp [hxy, hxa, hxb, hya, hyb, hab]
    have hBound := card_le_card hTouch
    rw [hCard] at hBound
    have hpart := touching_partition G E c
    have hdeg := (hxdeg c (mem_inter.mp hc).1).1
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair_eq_two_iff.mpr hde]; omega)).symm
  have hyc : y ≠ c := fun h => ((mem_fresh G).mp (mem_inter.mp hc).1).2 (h ▸ hyD)
  have hay : a ≠ y := fun h => ((mem_fresh G).mp (mem_sdiff.mp ha).1).2 (h.symm ▸ hyD)
  have hby : b ≠ y := fun h => ((mem_fresh G).mp (mem_sdiff.mp hb').1).2 (h.symm ▸ hyD)
  have hFar := (hydeg d (mem_sdiff.mp hd').1).2.2 (.inl (mem_sdiff.mp hd').2)
    e (mem_sdiff.mp he').1 hde.symm
  have hd5 := (hydeg d (mem_sdiff.mp hd').1).2.1 (mem_sdiff.mp hd').2
  have he5 := (hydeg e (mem_sdiff.mp he').1).2.1 (mem_sdiff.mp he').2
  have hChain : PairChain G C E a b y c d e := ⟨heE, hBudget, haE, hbE, hXold (mem_sdiff.mp ha).1,
    hXold (mem_sdiff.mp hb').1, ht a ha, ht b hb', hab, ⟨hyE, hcE⟩, hyc,
    ⟨hay, hac, hby, hbc⟩, hyF, hcF, hFar, ⟨hd5, he5⟩, ?_⟩
  · exact hn (hChain.progress hd hs hm)
  · intro w hw hwC hwL
    have hsub : w ∈ covered G D ∪ X := hcovE ▸ hw
    rcases mem_union.mp hsub with hwD | hwX
    · rw [hcov, mem_union] at hwD
      rcases mem_insert.mp (hwD.resolve_left hwC) with hwu | hwxy
      · obtain rfl := hwu
        obtain ⟨v, hv⟩ := hwL
        exact (fresh_not_core G hv (by simp [E, D])).elim
      · rcases mem_insert.mp hwxy with rfl | hwy
        · obtain ⟨v, hv⟩ := hwL
          exact (fresh_not_core G hv (mem_insert_self ..)).elim
        · obtain rfl := mem_singleton.mp hwy
          simp
    · rw [hX] at hwX
      simp only [mem_insert, mem_singleton] at hwX ⊢
      tauto

end ManyLeaves.Literature.GriggsWu
