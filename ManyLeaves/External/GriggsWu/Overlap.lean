module

public import ManyLeaves.External.GriggsWu.ThreeContacts

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A split with three children pays a deficit of at most two units. -/
theorem fresh_le_two_of_no_progress {C D : Finset V} (hn : ¬ Progress G C)
    (he : Expands G C D) (hb : credit G C - 2 ≤ credit G D)
    {v : V} (hv : v ∈ covered G D) : (fresh G D v).card ≤ 2 := by
  by_contra! h
  have hp : 0 < (fresh G D v).card := by omega
  have hc := card_insert_expanded G hp
  have hCD := card_le_card he.core_subset
  have hg := he.step_gain hv hp
  exact hn ((he.step hv hp).progress (by omega) (by omega))

/-- A split leaves at least the displayed credit when it covers children
and makes a specified set of previously live vertices dead. -/
theorem split_gain_of_deaths {D : Finset V} {v : V} {K : Finset V}
    (hv : v ∈ covered G D) (hf : 0 < (fresh G D v).card)
    (hk : K ⊆ dead G (insert v D)) (hd : Disjoint (dead G D) K) :
    credit G D + 3 * (fresh G D v).card - 7 + K.card ≤ credit G (insert v D) := by
  have hn := ((Expands.refl (G := G) D).step hv hf).dead_count hk hd
  have hc := covered_card_expand G hv
  have hs := card_insert_expanded G hf
  unfold credit
  omega

/-- If the split is outside the original covered set, its children cannot
have old contacts unless the resulting dead leaves pay off the deficit. -/
theorem no_old_contacts_of_split {C D : Finset V} {v a : V}
    (hn : ¬ Progress G C) (hCD : Expands G C D)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    (hvC : v ∉ covered G C) (hvD : v ∈ covered G D) (ha : a ∈ fresh G D v)
    (hg : credit G C - 2 ≤ credit G D + 3 * (fresh G D v).card - 7) :
    touching G C a = ∅ := by
  by_contra h
  have haD := ((mem_fresh G).mp ha).2
  have haC : a ∉ covered G C := fun h => haD (hCD.cover_subset h)
  have hp := card_pos.mpr ⟨a, ha⟩
  have ht := hm a haC (card_pos.mpr (ne_empty_iff_nonempty.mp h))
  have he := hCD.step hvD hp
  have havoid : Disjoint (touching G C a) (insert v D) := by
    rw [Finset.disjoint_left]
    intro w hw hwE
    obtain ⟨haw, hwC⟩ := (mem_touching G).mp hw
    rcases mem_insert.mp hwE with rfl | hwD
    · exact hvC hwC
    · exact haD ((mem_covered G).mpr (.inr ⟨w, hwD, haw.symm⟩))
  have hk := he.touching_dead haC (expand_cover_fresh G hvD ha) hs
  rw [sdiff_eq_left.mpr havoid] at hk
  have hdisj : Disjoint (dead G D) (touching G C a) := by
    rw [Finset.disjoint_left]
    intro w hw ht'
    have ha' := (mem_fresh G).mpr ⟨((mem_touching G).mp ht').1.symm, haD⟩
    rw [(mem_dead G).mp hw |>.2.2] at ha'
    exact notMem_empty _ ha'
  have hb := split_gain_of_deaths G hvD hp hk hdisj
  have hc := card_insert_expanded G hp
  have hCD' := card_le_card hCD.core_subset
  exact hn (he.progress (by omega) (by omega))

theorem touching_subset_of_cover {C D : Finset V} {S : Finset V} {v : V}
    (hc : covered G D = covered G C ∪ S) (hv : touching G C v = ∅) :
    touching G D v ⊆ S.erase v := by
  intro w hw
  obtain ⟨ha, hw⟩ := (mem_touching G).mp hw
  rw [hc, mem_union] at hw
  refine mem_erase.mpr ⟨ha.ne.symm, hw.resolve_left ?_⟩
  intro hw
  have := (mem_touching G).mpr ⟨ha, hw⟩
  simp [hv] at this

/-- A new death can be verified by covering all previously fresh neighbors
and leaving the vertex out of the expanded core. -/
theorem dead_of_split {D : Finset V} {v w : V}
    (hw : w ∈ covered G (insert v D)) (hne : w ≠ v)
    (hl : (fresh G D w).Nonempty) (hf : fresh G D w ⊆ covered G (insert v D)) :
    w ∈ dead G (insert v D) :=
  dead_of_fresh_subset G (subset_insert ..) hw
    (by
      obtain ⟨a, ha⟩ := hl
      simp [hne, fresh_not_core G ha]) hf

theorem disjoint_dead_of_live {D K : Finset V}
    (h : ∀ v ∈ K, (fresh G D v).Nonempty) : Disjoint (dead G D) K := by
  rw [Finset.disjoint_left]
  intro v hv hvK
  have hl := h v hvK
  rw [(mem_dead G).mp hv |>.2.2] at hl
  exact not_nonempty_empty hl

/-- A two-split with two new deaths pays a deficit of one unit. -/
theorem two_split_progress_of_two_deaths {C D : Finset V} {v p q : V}
    (he : Expands G C D) (hb : credit G C - 1 ≤ credit G D)
    (hv : v ∈ covered G D) (hf : (fresh G D v).card = 2)
    (hp : p ∈ dead G (insert v D)) (hq : q ∈ dead G (insert v D))
    (hlp : (fresh G D p).Nonempty) (hlq : (fresh G D q).Nonempty) (hne : p ≠ q) :
    Progress G C := by
  have hpos : 0 < (fresh G D v).card := by omega
  have hk : ({p, q} : Finset V) ⊆ dead G (insert v D) := by
    simp [insert_subset_iff, hp, hq]
  have hdisj := disjoint_dead_of_live G (K := {p, q}) (by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hlp
    · exact hlq)
  have hg := split_gain_of_deaths G hv hpos hk hdisj
  rw [card_pair_eq_two_iff.mpr hne] at hg
  have hc := card_insert_expanded G hpos
  have hCD := card_le_card he.core_subset
  exact (he.step hv hpos).progress (by omega) (by omega)

/-- Bound the new contacts of a child by the local covered vertices. -/
theorem touching_subset_of_layer {C D : Finset V} {S : Finset V} {u v : V}
    (hcov : covered G D = covered G C ∪ insert u S) (hu : u ∈ D)
    (hv : v ∉ covered G D) (ht : touching G C v = ∅) : touching G D v ⊆ S := by
  intro w hw
  have hsub := touching_subset_of_cover G hcov ht hw
  rcases mem_insert.mp (mem_erase.mp hsub).2 with rfl | hwS
  · exact (hv ((mem_covered G).mpr
      (.inr ⟨w, hu, ((mem_touching G).mp hw).1.symm⟩))).elim
  · exact hwS

end ManyLeaves.Literature.GriggsWu
