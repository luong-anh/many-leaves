module

public import ManyLeaves.External.GriggsWu.LowContacts

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem disjoint_triples_progress {C D : Finset V} {x y : V}
    (hE : Expands G C D) (hB : credit G C - 3 ≤ credit G D)
    (hx : x ∈ covered G D) (hy : y ∈ covered G D)
    (hFx : (fresh G D x).card = 3) (hFy : (fresh G D y).card = 3)
    (hdisj : Disjoint (fresh G D x) (fresh G D y)) : Progress G C := by
  have hp : 0 < (fresh G D x).card := by omega
  have hF := (Expands.refl (G := G) D).step hx hp
  have hfy : fresh G (insert x D) y = fresh G D y := by
    rw [fresh_expand G hx,sdiff_eq_left.mpr hdisj.symm]
  have hpy : 0 < (fresh G (insert x D) y).card := by rw [hfy]; omega
  have hgc := card_le_card hE.core_subset
  have hc₁ := card_insert_expanded G hp
  have hc₂ := card_insert_expanded G hpy
  have h0 := (Expands.refl (G := G) D).step_gain hx hp
  have h1 := hF.step_gain (hF.cover_subset hy) hpy
  rw [hfy] at h1
  exact (hE.trans (hF.step (hF.cover_subset hy) hpy)).progress (by omega) (by omega)

private theorem equal_triples_progress {C D : Finset V} {x y : V}
    (hE : Expands G C D) (hB : credit G C - 3 ≤ credit G D)
    (hx : x ∈ covered G D) (hy : y ∈ covered G D) (hxy : x ≠ y)
    (hF : (fresh G D x).card = 3) (he : fresh G D x = fresh G D y) : Progress G C := by
  have hp : 0 < (fresh G D x).card := by omega
  have hF' := (Expands.refl (G := G) D).step hx hp
  have hyn : y ∉ D := fun h => by
    have hz := fresh_card_zero G h
    rw [← he,hF] at hz
    exact (by decide : (3 : ℕ) ≠ 0) hz
  have hyd := dead_of_fresh_subset G hF'.core_subset (hF'.cover_subset hy)
    (show y ∉ insert x D by simp [hxy.symm,hyn]) (he ▸ expand_cover_fresh G hx)
  have hdisj : Disjoint (dead G D) {y} := by
    rw [Finset.disjoint_left]
    intro w hw hm
    obtain rfl := mem_singleton.mp hm
    have hz := (mem_dead G).mp hw |>.2.2
    rw [← he] at hz
    simp [hz] at hp
  have hM := hF'.dead_count (singleton_subset_iff.mpr hyd) hdisj
  rw [card_singleton] at hM
  have hN := covered_card_expand G hx
  have hcard := card_insert_expanded G hp
  have hgrow := card_le_card hE.core_subset
  exact (hE.trans hF').progress (by omega) (by unfold credit at hB ⊢; omega)

/-- Exclusive children have degree five and meet both siblings. A common
child has degree at most six, and degree six forces both sibling edges.
These are the degree restrictions used in the overlapping cases. -/
private theorem overlapping_triple_degrees {C D : Finset V} {u x y : V}
    (hd : ∀ w, 5 ≤ G.degree w) (hn : ¬ Progress G C) (hE : Expands G C D)
    (hB : credit G C - 3 ≤ credit G D)
    (hcov : covered G D = covered G C ∪ {u,x,y}) (hu : u ∈ D)
    (hf : (fresh G D x).card = 3) {a : V} (ha : a ∈ fresh G D x)
    (haT : touching G C a = ∅) :
    G.degree a ≤ 6 ∧
      (a ∉ fresh G D y → G.degree a = 5) ∧
      (a ∉ fresh G D y ∨ G.degree a = 6 →
        ∀ b ∈ fresh G D x, b ≠ a → G.Adj a b) := by
  have hx : x ∈ covered G D := by simp [hcov]
  have haD := ((mem_fresh G).mp ha).2
  have hp : 0 < (fresh G D x).card := by omega
  let E := insert x D
  have hEE : Expands G D E := (Expands.refl (G := G) D).step hx hp
  have haE : a ∈ covered G E := expand_cover_fresh G hx ha
  have hsmall : (fresh G E a).card ≤ 2 := by
    by_contra! h
    have hpA : 0 < (fresh G E a).card := by omega
    have h0 := (Expands.refl (G := G) D).step_gain hx hp
    change credit G D + 3 * (fresh G D x).card - 7 ≤ credit G E at h0
    have h1 := hEE.step_gain haE hpA
    have hc0 := card_insert_expanded G hp
    change E.card = D.card + 1 at hc0
    have hc1 := card_insert_expanded G hpA
    have hCD := card_le_card hE.core_subset
    exact hn ((hE.trans (hEE.step haE hpA)).progress (by omega) (by omega))
  have ht : touching G D a ⊆ ({x,y} : Finset V) := by
    intro w hw
    obtain ⟨haw,hwD⟩ := (mem_touching G).mp hw
    rw [hcov,mem_union,mem_insert] at hwD
    rcases hwD with hwC | rfl | hw
    · have hcontra := (mem_touching G).mpr ⟨haw,hwC⟩
      rw [haT] at hcontra
      exact (notMem_empty _ hcontra).elim
    · exact (haD ((mem_covered G).mpr (.inr ⟨w,hu,haw.symm⟩))).elim
    · exact hw
  have ht2 := (card_le_card ht).trans (card_insert_le x {y})
  rw [card_singleton] at ht2
  have ht1 (h : a ∉ fresh G D y) : (touching G D a).card ≤ 1 := by
    have hh : touching G D a ⊆ {x} := by
      intro w hw
      rcases mem_insert.mp (ht hw) with rfl | hw'
      · exact mem_singleton_self _
      · obtain rfl := mem_singleton.mp hw'
        exact (h ((mem_fresh G).mpr ⟨((mem_touching G).mp hw).1.symm,haD⟩)).elim
    simpa using card_le_card hh
  let S := (fresh G D x).filter (G.Adj a)
  have hS : S ⊆ (fresh G D x).erase a := by
    intro v hv
    obtain ⟨hv,hh⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨hh.ne.symm,hv⟩
  have hsize : ((fresh G D x).erase a).card = 2 := by rw [card_erase_of_mem ha,hf]
  have hSle : S.card ≤ 2 := hsize ▸ card_le_card hS
  have he : touching G E a = touching G D a ∪ S := by
    ext w
    simp only [mem_touching,mem_union,mem_filter,S,E,covered_expand G hx]
    tauto
  have hdisj : Disjoint (touching G D a) S := by
    rw [Finset.disjoint_left]
    intro v hv hvS
    exact ((mem_fresh G).mp (mem_filter.mp hvS).1).2 ((mem_touching G).mp hv).2
  have hT : (touching G E a).card = (touching G D a).card + S.card := by
    rw [he,card_union_of_disjoint hdisj]
  have hpart := touching_partition G E a
  have hamin := hd a
  refine ⟨by omega,fun h => by have := ht1 h; omega,?_⟩
  intro h b hb hba
  have hScard : S.card = 2 := by
    rcases h with h | h
    · have := ht1 h
      omega
    · omega
  have hEq := eq_of_subset_of_card_le hS (by rw [hsize,hScard])
  exact (mem_filter.mp (hEq.symm ▸ mem_erase.mpr ⟨hba,hb⟩)).2

/-- The three-contact configuration after the first two expansions.
The two triples have no neighbors in the old tree and overlap in
one or two vertices, since the disjoint and equal triples pay for
their expansions directly. -/
@[expose] def ThreeContactOverlap (C : Finset V) (u : V) : Prop :=
    ∃ r ∈ touching G C u, ∃ x y : V, x ≠ y ∧ fresh G C u = {x,y} ∧ G.Adj x y ∧
      G.degree x = 5 ∧ G.degree y = 5 ∧
      let D := insert u (insert r C)
      Expands G C D ∧ D.card = C.card + 2 ∧ covered G D = covered G C ∪ {u,x,y} ∧
      credit G C - 3 ≤ credit G D ∧
      (fresh G D x).card = 3 ∧ (fresh G D y).card = 3 ∧
      (∀ a ∈ fresh G D x ∪ fresh G D y, touching G C a = ∅) ∧
      (∀ a ∈ fresh G D x,
        G.degree a ≤ 6 ∧ (a ∉ fresh G D y → G.degree a = 5) ∧
        (a ∉ fresh G D y ∨ G.degree a = 6 → ∀ b ∈ fresh G D x, b ≠ a → G.Adj a b)) ∧
      (∀ a ∈ fresh G D y,
        G.degree a ≤ 6 ∧ (a ∉ fresh G D x → G.degree a = 5) ∧
        (a ∉ fresh G D x ∨ G.degree a = 6 → ∀ b ∈ fresh G D y, b ≠ a → G.Adj a b)) ∧
      1 ≤ (fresh G D x ∩ fresh G D y).card ∧ (fresh G D x ∩ fresh G D y).card ≤ 2

theorem three_contact_overlap {C : Finset V} {u : V} (hd : ∀ w, 5 ≤ G.degree w)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hn : ¬ Progress G C) (hu : u ∉ covered G C)
    (huT : (touching G C u).card = 3) (hu5 : G.degree u = 5)
    (ht : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card) :
    ThreeContactOverlap G C u := by
  have hf := touching_partition G C u
  obtain ⟨x,y,hxy,hXY⟩ := card_eq_two.mp (by omega : (fresh G C u).card = 2)
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (touching G C u).card)
  have ht' (w : V) (hw : w ∉ covered G C) (hp : 0 < (touching G C w).card) :
      (touching G C u).card ≤ (touching G C w).card := huT ▸ ht w hw hp
  obtain ⟨hE,hD,hcov,hB,hchild⟩ := low_contact_star G hd hs hn hu hr (by omega) (by omega) hu5 ht'
  let D := insert u (insert r C)
  have hx : x ∈ fresh G C u := by simp [hXY]
  have hy : y ∈ fresh G C u := by simp [hXY]
  obtain ⟨-,hxd,hxf,hcl⟩ := hchild x hx
  obtain ⟨-,hyd,hyf,-⟩ := hchild y hy
  rw [huT] at hxf hyf
  have hxD : x ∈ covered G D := by simp [D,hcov,hx]
  have hyD : y ∈ covered G D := by simp [D,hcov,hy]
  rw [huT] at hB
  have hB' : credit G C - 3 ≤ credit G D := by dsimp only [D]; omega
  have hno_disj : ¬ Disjoint (fresh G D x) (fresh G D y) :=
    fun h => hn (disjoint_triples_progress G hE hB' hxD hyD hxf hyf h)
  have hne : fresh G D x ≠ fresh G D y :=
    fun h => hn (equal_triples_progress G hE hB' hxD hyD hxy hxf h)
  have hp : 1 ≤ (fresh G D x ∩ fresh G D y).card := by
    by_contra! h
    exact hno_disj (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have hq : (fresh G D x ∩ fresh G D y).card ≤ 2 := by
    by_contra! h
    have hx' := eq_of_subset_of_card_le (inter_subset_left (s₁ := fresh G D x) (s₂ := fresh G D y))
      (by change (fresh G D x).card = 3 at hxf; omega)
    have hy' := eq_of_subset_of_card_le (inter_subset_right (s₁ := fresh G D x) (s₂ := fresh G D y))
      (by change (fresh G D y).card = 3 at hyf; omega)
    exact hne (hx'.symm.trans hy')
  have hCov : covered G D = covered G C ∪ {u,x,y} := by rw [hcov,hXY]
  have hnold (a : V) (ha : a ∈ fresh G D x ∪ fresh G D y) : touching G C a = ∅ := by
    have help {w : V} (hw : w ∈ fresh G C u) (hh : a ∈ fresh G D w) :
        touching G C a = ∅ := by
      have hfc := (hchild w hw).2.2.1
      rw [huT] at hfc
      change (fresh G D w).card = 3 at hfc
      exact second_child_no_contacts G hs hn hu hr (fun v hv hh => (ht v hv hh).trans' (by decide))
        hw hh (by change credit G C + 5 ≤ credit G D + 3 * (fresh G D w).card; omega) hE
    exact (mem_union.mp ha).elim (help hx) (help hy)
  refine ⟨r,hr,x,y,hxy,hXY,hcl y hy hxy,hxd,hyd,hE,hD,hCov,hB',hxf,hyf,hnold,?_,?_,hp,hq⟩
  · intro a ha
    exact overlapping_triple_degrees G hd hn hE hB' hCov (mem_insert_self ..) hxf ha
      (hnold a (mem_union_left _ ha))
  · intro a ha
    have hyCov : covered G D = covered G C ∪ {u,y,x} := by rw [hCov,pair_comm x y]
    exact overlapping_triple_degrees G hd hn hE hB' hyCov (mem_insert_self ..) hyf ha
      (hnold a (mem_union_right _ ha))

end ManyLeaves.Literature.GriggsWu
