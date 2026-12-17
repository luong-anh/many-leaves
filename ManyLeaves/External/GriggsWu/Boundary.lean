module

public import ManyLeaves.External.GriggsWu.Expansion

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- O1. A leaf with at least three outside neighbors pays for its own expansion. -/
theorem three_split {C : Finset V} {r : V} (hr : r ∈ covered G C)
    (hf : 3 ≤ (fresh G C r).card) : Progress G C := by
  have hp : 0 < (fresh G C r).card := by omega
  let h := Expands.refl (G := G) C
  have hg := h.step_gain hr hp
  have hc := card_insert_expanded G hp
  exact (h.step hr hp).progress (by omega) (by omega)

/-- The elementary O2 move when one split covers every outside neighbor of another leaf. -/
theorem two_split_kills {C : Finset V} {r s : V} (hr : r ∈ covered G C)
    (hs : s ∈ covered G C) (hrs : r ≠ s) (hf : 2 ≤ (fresh G C r).card)
    (hp : 0 < (fresh G C s).card) (hsub : fresh G C s ⊆ fresh G C r) :
    Progress G C := by
  have hrp : 0 < (fresh G C r).card := by omega
  have hsC : s ∉ C := fun h => Nat.not_lt_zero _ (fresh_card_zero G h ▸ hp)
  have hE := (Expands.refl (G := G) C).step hr hrp
  have hd : s ∈ dead G (insert r C) :=
    dead_of_fresh_subset G hE.core_subset (hE.cover_subset hs) (by simp [Ne.symm hrs, hsC])
      (hsub.trans (expand_cover_fresh G hr))
  have hdisj : Disjoint (dead G C) {s} := by
    rw [Finset.disjoint_left]
    intro w hw hm
    obtain rfl := mem_singleton.mp hm
    have he := (mem_dead G).mp hw |>.2.2
    simp [he] at hp
  have hD := hE.dead_count (singleton_subset_iff.mpr hd) hdisj
  have hN := covered_card_expand G hr
  have hC := card_insert_expanded G hrp
  simp only [card_singleton] at hD
  exact hE.progress (by omega) (by unfold credit; omega)

/-- The O2 move at an outside vertex with just one neighbor in the tree. -/
theorem two_split_unique_touch {C : Finset V} {r v : V} (hr : r ∈ covered G C)
    (hv : v ∈ fresh G C r) (hs : (fresh G C r).card ≤ 2)
    (ht : (touching G C v).card = 1) (hd : 5 ≤ G.degree v) : Progress G C := by
  have hPr := card_pos.mpr ⟨v,hv⟩
  let D := insert r C
  have hE : Expands G C D := (Expands.refl (G := G) C).step hr hPr
  have hvD : v ∈ covered G D := expand_cover_fresh G hr hv
  have hnot : v ∉ fresh G C v := fun h => G.irrefl ((mem_fresh G).mp h).1
  have hI : (fresh G C v ∩ fresh G C r).card + 1 ≤ (fresh G C r).card := by
    have hsub : fresh G C v ∩ fresh G C r ⊆ (fresh G C r).erase v := by
      intro w hw
      exact mem_erase.mpr ⟨fun he => hnot (he ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem hv] at hcard
    omega
  have hnew := card_sdiff_add_card_inter (fresh G C v) (fresh G C r)
  have hF : (fresh G D v).card + (fresh G C r).card ≥ 5 := by
    rw [show D = insert r C from rfl, fresh_expand G hr]
    have hpart := touching_partition G C v
    omega
  have hPv : 0 < (fresh G D v).card := by omega
  have hg := (Expands.refl (G := G) C).step_gain hr hPr
  have hg' := hE.step_gain hvD hPv
  have hc := card_insert_expanded G hPr
  have hc' := card_insert_expanded G hPv
  change D.card = C.card + 1 at hc
  change credit G C + 3 * (fresh G C r).card - 7 ≤ credit G D at hg
  exact (hE.step hvD hPv).progress (by omega) (by omega)

/-- Add one outside vertex when each old leaf has at most one outside neighbor. -/
theorem attach {C : Finset V} {r v : V} (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hv : v ∉ covered G C) (hr : r ∈ touching G C v) :
    let D := insert r C
    Expands G C D ∧ D.card = C.card + 1 ∧ covered G D = insert v (covered G C) ∧
      credit G C + (touching G C v).card - 5 ≤ credit G D := by
  obtain ⟨ha,hB⟩ := (mem_touching G).mp hr
  have hf := fresh_singleton G ha.symm hv (hs r hB)
  have hp : 0 < (fresh G C r).card := by simp [hf]
  have hE := (Expands.refl (G := G) C).step hB hp
  have hcov := singleton_cover G hB hf
  have hcv : v ∈ covered G (insert r C) := hcov ▸ mem_insert_self ..
  have hc := card_insert_expanded G hp
  refine ⟨hE, hc, hcov, ?_⟩
  have hsub : (touching G C v).erase r ⊆ touching G C v \ insert r C := by
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    have hwC := fresh_not_core G ((mem_fresh G).mpr
      ⟨((mem_touching G).mp hw).1.symm,hv⟩)
    exact mem_sdiff.mpr ⟨hw, by simp [hne,hwC]⟩
  have hD := hE.dead_count (hsub.trans (hE.touching_dead hv hcv hs))
    ((touching_disjoint_dead G hv).mono_right (erase_subset ..))
  rw [card_erase_of_mem hr] at hD
  have hN := congrArg Finset.card hcov
  rw [card_insert_of_notMem hv] at hN
  unfold credit
  have hpos := card_pos.mpr ⟨r,hr⟩
  omega

/-- O7. One new vertex pays for itself when it kills at least four old leaves. -/
theorem five_touches {C : Finset V} {v : V} (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hv : v ∉ covered G C) (hk : 5 ≤ (touching G C v).card) : Progress G C := by
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (touching G C v).card)
  obtain ⟨hE,hc,-,hg⟩ := attach G hs hv hr
  exact hE.progress (by omega) (by omega)

/-- Add a vertex of the boundary and expand it to all of its neighbors. The
initial move kills all but one of its old neighbors. -/
theorem attach_star {C : Finset V} {r v : V}
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hv : v ∉ covered G C) (hr : r ∈ touching G C v) (hf : 0 < (fresh G C v).card) :
    let D := insert v (insert r C)
    Expands G C D ∧ D.card = C.card + 2 ∧ covered G D = covered G C ∪ insert v (fresh G C v) ∧
      credit G C + 3 * (fresh G C v).card + (touching G C v).card - 12 ≤ credit G D := by
  obtain ⟨hE,hc,hco,hg⟩ := attach G hs hv hr
  have hcv : v ∈ covered G (insert r C) := hco ▸ mem_insert_self ..
  have he : fresh G (insert r C) v = fresh G C v := by
    ext w
    simp only [mem_fresh, hco, mem_insert, not_or]
    exact ⟨fun hh => ⟨hh.1,hh.2.2⟩, fun hh =>
      ⟨hh.1,fun he => G.irrefl (he ▸ hh.1),hh.2⟩⟩
  have hp : 0 < (fresh G (insert r C) v).card := he ▸ hf
  have hg' := hE.step_gain hcv hp
  rw [he] at hg'
  refine ⟨hE.step hcv hp, ?_, ?_, by omega⟩
  · rw [card_insert_expanded G hp,hc]
  · rw [covered_expand G hcv, he, hco]
    ext w
    simp only [mem_union, mem_insert]
    tauto

/-- O3 and the high-degree branches of O4 through O6. -/
theorem star_progress {C : Finset V} {v : V}
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hv : v ∉ covered G C) (ht : 0 < (touching G C v).card)
    (hf : 0 < (fresh G C v).card) (hg : 12 ≤ 3 * (fresh G C v).card + (touching G C v).card) :
    Progress G C := by
  obtain ⟨r,hr⟩ := card_pos.mp ht
  obtain ⟨hE,hc,-,hg'⟩ := attach_star G hs hv hr hf
  exact hE.progress (by omega) (by omega)

private theorem touching_disjoint {C : Finset V} {u v : V}
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hu : u ∉ covered G C) (hv : v ∉ covered G C) (hne : u ≠ v) :
    Disjoint (touching G C u) (touching G C v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  obtain ⟨ha,hB⟩ := (mem_touching G).mp hwu
  have hf := fresh_singleton G ha.symm hu (hs w hB)
  have hm := (mem_fresh G).mpr ⟨((mem_touching G).mp hwv).1.symm,hv⟩
  rw [hf] at hm
  exact hne (mem_singleton.mp hm).symm

theorem touching_card_after_star {C : Finset V} {r u v : V}
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hu : u ∉ covered G C) (hv : v ∈ fresh G C u) (hr : r ∈ touching G C u) :
    let D := insert u (insert r C)
    (dead G C).card + ((touching G C u).card - 1) + (touching G C v).card ≤
      (dead G D).card := by
  obtain ⟨ha,hvC⟩ := (mem_fresh G).mp hv
  have hne := ha.ne
  obtain ⟨hE,-,hco,-⟩ := attach_star G hs hu hr (card_pos.mpr ⟨v,hv⟩)
  dsimp only
  let F := (touching G C u).erase r ∪ touching G C v
  have hdisj := touching_disjoint G hs hu hvC hne
  have hF : F ⊆ dead G (insert u (insert r C)) := by
    apply union_subset
    · apply Subset.trans _ (hE.touching_dead hu (by simp [hco]) hs)
      intro w hw
      obtain ⟨hne,hw⟩ := mem_erase.mp hw
      obtain ⟨ha,hwB⟩ := (mem_touching G).mp hw
      have hwC := fresh_not_core G ((mem_fresh G).mpr ⟨ha.symm,hu⟩)
      have hwU : w ≠ u := fun h => hu (h ▸ hwB)
      exact mem_sdiff.mpr ⟨hw,by simp [hwU,hne,hwC]⟩
    · apply Subset.trans _ (hE.touching_dead hvC (by simp [hco,hv]) hs)
      intro w hw
      obtain ⟨ha,hwB⟩ := (mem_touching G).mp hw
      have hwC := fresh_not_core G ((mem_fresh G).mpr ⟨ha.symm,hvC⟩)
      have hwU : w ≠ u := fun h => hu (h ▸ hwB)
      have hwR : w ≠ r := fun h => Finset.disjoint_left.mp hdisj hr (h ▸ hw)
      exact mem_sdiff.mpr ⟨hw,by simp [hwU,hwR,hwC]⟩
  have hFd : Disjoint (dead G C) F := by
    apply disjoint_union_right.mpr
    exact ⟨(touching_disjoint_dead G hu).mono_right (erase_subset ..),touching_disjoint_dead G hvC⟩
  have hct := hE.dead_count hF hFd
  rw [show F = _ from rfl, card_union_of_disjoint (hdisj.mono_left (erase_subset ..)),
    card_erase_of_mem hr] at hct
  omega

theorem fresh_after_star_of_no_touch {C : Finset V} {u v r : V}
    (hv : (touching G C v).card = 0) (hvf : v ∈ fresh G C u)
    (hco : covered G (insert u (insert r C)) = covered G C ∪ insert u (fresh G C u)) :
    G.degree v ≤ (fresh G (insert u (insert r C)) v).card + (fresh G C u).card := by
  have hs : touching G (insert u (insert r C)) v ⊆ (insert u (fresh G C u)).erase v := by
    intro w hw
    obtain ⟨ha,hw⟩ := (mem_touching G).mp hw
    rw [hco,mem_union] at hw
    refine mem_erase.mpr ⟨ha.ne.symm,hw.resolve_left ?_⟩
    intro h
    have hm := (mem_touching G).mpr ⟨ha,h⟩
    rw [card_eq_zero.mp hv] at hm
    exact notMem_empty _ hm
  have hcard := card_le_card hs
  rw [card_erase_of_mem (mem_insert_of_mem hvf)] at hcard
  have hn := card_insert_le u (fresh G C u)
  have hd := touching_partition G (insert u (insert r C)) v
  omega

theorem star_cover_card {C : Finset V} {u : V}
    (hu : u ∉ covered G C) :
    (covered G C ∪ insert u (fresh G C u)).card =
      (covered G C).card + (fresh G C u).card + 1 := by
  rw [card_union_of_disjoint,card_insert_of_notMem]
  · omega
  · exact fun h => G.irrefl ((mem_fresh G).mp h).1
  · rw [Finset.disjoint_left]
    intro w hw hm
    rcases mem_insert.mp hm with rfl | hm
    · exact hu hw
    · exact ((mem_fresh G).mp hm).2 hw

theorem star_child_avoids_old {C : Finset V} {u v : V}
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (ht : ∀ w ∉ covered G C, 0 < (touching G C w).card →
      (touching G C u).card ≤ (touching G C w).card)
    (hn : ¬ Progress G C) (hu : u ∉ covered G C)
    (huT : 0 < (touching G C u).card) (hu3 : (touching G C u).card ≤ 3)
    (huD : 5 ≤ G.degree u) (hv : v ∈ fresh G C u) : (touching G C v).card = 0 := by
  by_contra ha
  have htv := ht v ((mem_fresh G).mp hv).2 (by omega)
  obtain ⟨r,hr⟩ := card_pos.mp huT
  have hp := card_pos.mpr ⟨v,hv⟩
  obtain ⟨he,hc,hco,-⟩ := attach_star G hs hu hr hp
  have hds := touching_card_after_star G hs hu hv hr
  have hpart := touching_partition G C u
  have hN : (covered G (insert u (insert r C))).card = _ := hco ▸ star_cover_card G hu
  exact hn (he.progress (by omega) (by unfold credit; omega))


private theorem four_touches_split {C : Finset V} {u : V}
    (hd : ∀ w, 5 ≤ G.degree w)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (ht : ∀ w ∉ covered G C, 0 < (touching G C w).card → 4 ≤ (touching G C w).card)
    (hu : u ∉ covered G C) (huT : 4 ≤ (touching G C u).card)
    (huF : 2 ≤ (fresh G C u).card) : Progress G C := by
  by_cases hthree : 3 ≤ (fresh G C u).card
  · exact star_progress G hs hu (by omega) (by omega) (by omega)
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (touching G C u).card)
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (fresh G C u).card)
  have hvC := ((mem_fresh G).mp hv).2
  obtain ⟨he,hc,hco,hg⟩ := attach_star G hs hu hr (by omega : 0 < (fresh G C u).card)
  by_cases hvT : 0 < (touching G C v).card
  · have htv := ht v hvC hvT
    have hds := touching_card_after_star G hs hu hv hr
    have hN : (covered G (insert u (insert r C))).card = _ := hco ▸ star_cover_card G hu
    exact he.progress (by omega) (by unfold credit; omega)
  · have hcv : v ∈ covered G (insert u (insert r C)) := by simp [hco,hv]
    have hdeg := hd v
    have hb := fresh_after_star_of_no_touch G (by omega) hv hco
    have hpos : 0 < (fresh G (insert u (insert r C)) v).card := by omega
    have hgain := he.step_gain hcv hpos
    have hgrow := card_insert_expanded G hpos
    exact (he.step hcv hpos).progress (by omega) (by omega)

/-- O6. Four contacts allow an expansion even when every boundary vertex
adds only one vertex outside the partial tree. -/
theorem four_touches {C : Finset V} {u : V}
    (hd : ∀ w, 5 ≤ G.degree w)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (ht : ∀ w ∉ covered G C, 0 < (touching G C w).card → 4 ≤ (touching G C w).card)
    (hu : u ∉ covered G C) (huT : (touching G C u).card = 4) : Progress G C := by
  by_cases huF : 2 ≤ (fresh G C u).card
  · exact four_touches_split G hd hs ht hu (by omega) huF
  have hpart := touching_partition G C u
  have hdu := hd u
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (fresh G C u).card)
  obtain ⟨huv,hvC⟩ := (mem_fresh G).mp hv
  have huf := fresh_singleton G huv hvC (by omega)
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (touching G C u).card)
  by_cases hvT : 0 < (touching G C v).card
  · have htv := ht v hvC hvT
    by_cases hlarge : 5 ≤ (touching G C v).card
    · exact five_touches G hs hvC hlarge
    by_cases hvF : 2 ≤ (fresh G C v).card
    · exact four_touches_split G hd hs ht hvC htv hvF
    have hvf := fresh_singleton G huv.symm hu (by omega)
    obtain ⟨s,hsT⟩ := card_pos.mp hvT
    obtain ⟨hex,hc,hco,-⟩ := attach G hs hu hr
    have hrB := ((mem_touching G).mp hr).2
    have hsB := ((mem_touching G).mp hsT).2
    have hsf := fresh_singleton G ((mem_touching G).mp hsT).1.symm hvC (hs s hsB)
    have hrf := fresh_singleton G ((mem_touching G).mp hr).1.symm hu (hs r hrB)
    have hsf' : fresh G (insert r C) s = {v} := by
      rw [fresh_expand G hrB,hsf,hrf]
      simp [huv.ne.symm]
    let D := insert s (insert r C)
    have hp : 0 < (fresh G (insert r C) s).card := by simp [hsf']
    have hE : Expands G C D := hex.step (hex.cover_subset hsB) hp
    have hcard : D.card = C.card + 2 := by
      change (insert s (insert r C)).card = _
      rw [card_insert_expanded G hp,hc]
    have hcover : covered G D = insert u (insert v (covered G C)) := by
      change covered G (insert s (insert r C)) = _
      rw [singleton_cover G (hex.cover_subset hsB) hsf',hco,insert_comm]
    have hdisj := touching_disjoint G hs hu hvC huv.ne
    let K := (touching G C u).erase r ∪ (touching G C v).erase s
    have hKdead : K ⊆ dead G D := by
      have death {a z : V} (ha : a ∉ covered G C) (htz : z ∈ touching G C a)
          (hzr : z ≠ r) (hzs : z ≠ s) (haD : a ∈ covered G D) :
          z ∈ dead G D := by
        apply hE.touching_dead ha haD hs
        have hzC := fresh_not_core G ((mem_fresh G).mpr ⟨((mem_touching G).mp htz).1.symm,ha⟩)
        exact mem_sdiff.mpr ⟨htz,by simp [D,hzr,hzs,hzC]⟩
      apply union_subset
      · intro z hz
        obtain ⟨hne,hz⟩ := mem_erase.mp hz
        exact death hu hz hne
          (fun he => Finset.disjoint_left.mp hdisj hz (he ▸ hsT)) (by simp [hcover])
      · intro z hz
        obtain ⟨hne,hz⟩ := mem_erase.mp hz
        exact death hvC hz
          (fun he => Finset.disjoint_left.mp hdisj (he ▸ hr) hz) hne (by simp [hcover])
    have hKsub : K ⊆ covered G C := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact ((mem_touching G).mp (mem_erase.mp hz).2).2
      · exact ((mem_touching G).mp (mem_erase.mp hz).2).2
    have hKdisj : Disjoint (dead G C) K :=
      disjoint_union_right.mpr ⟨(touching_disjoint_dead G hu).mono_right (erase_subset ..),
        (touching_disjoint_dead G hvC).mono_right (erase_subset ..)⟩
    have hnew {a b : V} (ha : a ∉ covered G C) (haD : a ∈ covered G D)
        (hbD : b ∈ covered G D) (hf : fresh G C a = {b}) : a ∈ dead G D := by
      refine dead_of_fresh_subset G hE.core_subset haD ?_ (by simpa [hf] using hbD)
      simp [D,show a ≠ s from fun he => ha (he ▸ hsB),
        show a ≠ r from fun he => ha (he ▸ hrB),
        show a ∉ C from fun h => ha (sub_covered G C h)]
    have hUd := hnew hu (by simp [hcover]) (by simp [hcover]) huf
    have hVd := hnew hvC (by simp [hcover]) (by simp [hcover]) hvf
    have htot := hE.dead_count (insert_subset hUd (insert_subset hVd hKdead))
      (show Disjoint (dead G C) (insert u (insert v K)) from by
        rw [Finset.disjoint_left]
        intro z hz hm
        rcases mem_insert.mp hm with rfl | hm
        · exact hu ((mem_dead G).mp hz).1
        rcases mem_insert.mp hm with rfl | hm
        · exact hvC ((mem_dead G).mp hz).1
        · exact Finset.disjoint_left.mp hKdisj hz hm)
    have hKn := card_union_of_disjoint
      (hdisj.mono (erase_subset r _) (erase_subset s _))
    rw [card_erase_of_mem hr,card_erase_of_mem hsT] at hKn
    change K.card = _ at hKn
    have huK : u ∉ K := fun h => hu (hKsub h)
    rw [card_insert_of_notMem (by simp [huv.ne,huK]),
      card_insert_of_notMem (fun h => hvC (hKsub h))] at htot
    have hN := congrArg Finset.card hcover
    rw [card_insert_of_notMem (by simp [huv.ne,hu]),card_insert_of_notMem hvC] at hN
    exact hE.progress (by omega) (by unfold credit; omega)
  · obtain ⟨hE,hc,hco,hg⟩ := attach_star G hs hu hr (by simp [huf])
    have hvD : v ∈ covered G (insert u (insert r C)) := by simp [hco,hv]
    have hdeg := hd v
    have hb := fresh_after_star_of_no_touch G (by omega) hv hco
    rw [huf,card_singleton] at hb hg
    have hp : 0 < (fresh G (insert u (insert r C)) v).card := by omega
    have hgain := hE.step_gain hvD hp
    have hgrow := card_insert_expanded G hp
    exact (hE.step hvD hp).progress (by omega) (by omega)

end ManyLeaves.Literature.GriggsWu
