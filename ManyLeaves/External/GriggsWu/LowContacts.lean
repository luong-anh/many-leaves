module

public import ManyLeaves.External.GriggsWu.Boundary
import Mathlib.Combinatorics.Enumerative.DoubleCounting

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The initial local configuration of Griggs–Wu, Lemmas 2 and 3.
The number of old contacts is two or three, the central vertex has degree
five, and its children form a clique of degree-five vertices with no old
contacts. -/
theorem low_contact_star {C : Finset V} {u r : V}
    (hd : ∀ w, 5 ≤ G.degree w)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hn : ¬ Progress G C) (hu : u ∉ covered G C) (hr : r ∈ touching G C u)
    (hu2 : 2 ≤ (touching G C u).card) (hu3 : (touching G C u).card ≤ 3)
    (hdu : G.degree u = 5)
    (ht : ∀ w ∉ covered G C, 0 < (touching G C w).card →
      (touching G C u).card ≤ (touching G C w).card) :
    let A := fresh G C u
    let D := insert u (insert r C)
    Expands G C D ∧ D.card = C.card + 2 ∧ covered G D = covered G C ∪ insert u A ∧
    credit G C + (3 - 2 * ((touching G C u).card : ℤ)) ≤ credit G D ∧
    (∀ x ∈ A, (touching G C x).card = 0 ∧ G.degree x = 5 ∧
      (fresh G D x).card = (touching G C u).card ∧
      ∀ y ∈ A, x ≠ y → G.Adj x y) := by
  dsimp only
  have hpart := touching_partition G C u
  have hA : 0 < (fresh G C u).card := by omega
  obtain ⟨hE,hD,hcov,hcredit⟩ := attach_star G hs hu hr hA
  have hB : credit G C + (3 - 2 * ((touching G C u).card : ℤ)) ≤
      credit G (insert u (insert r C)) := by omega
  refine ⟨hE,hD,hcov,hB,?_⟩
  intro x hx
  have hxC := ((mem_fresh G).mp hx).2
  have hxT := star_child_avoids_old G hs ht hn hu (by omega) hu3 (by omega) hx
  have hxD : x ∈ covered G (insert u (insert r C)) := by simp [hcov,hx]
  have hxd := hd x
  have hS := fresh_after_star_of_no_touch G hxT hx hcov
  have hsmall : (fresh G (insert u (insert r C)) x).card ≤ (touching G C u).card := by
    by_contra! h
    have hp : 0 < (fresh G (insert u (insert r C)) x).card := by omega
    have hX := card_insert_expanded G hp
    have hgain := hE.step_gain hxD hp
    exact hn ((hE.step hxD hp).progress (by omega) (by omega))
  have hxf : (fresh G (insert u (insert r C)) x).card = (touching G C u).card := by omega
  refine ⟨hxT,by omega,hxf,?_⟩
  have hsub : touching G (insert u (insert r C)) x ⊆ (insert u (fresh G C u)).erase x := by
    intro w hw
    obtain ⟨ha,hw⟩ := (mem_touching G).mp hw
    rw [hcov,mem_union] at hw
    refine mem_erase.mpr ⟨ha.ne.symm,hw.resolve_left ?_⟩
    intro h
    have hm := (mem_touching G).mpr ⟨ha,h⟩
    rw [card_eq_zero.mp hxT] at hm
    exact notMem_empty _ hm
  have hcard : ((insert u (fresh G C u)).erase x).card = (fresh G C u).card := by
    rw [card_erase_of_mem (mem_insert_of_mem hx),card_insert_of_notMem]
    · omega
    · exact fun h => G.irrefl ((mem_fresh G).mp h).1
  have hxpart := touching_partition G (insert u (insert r C)) x
  have he := eq_of_subset_of_card_le hsub (by omega)
  intro y hy hxy
  have hyx : y ∈ (insert u (fresh G C u)).erase x := mem_erase.mpr ⟨hxy.symm,mem_insert_of_mem hy⟩
  exact ((mem_touching G).mp (he ▸ hyx)).1

/-- Covered neighbors of a newly reached child exclude that child itself. -/
private theorem lost_at_most_siblings {D : Finset V} {x a : V}
    (hx : x ∈ covered G D) (ha : a ∈ fresh G D x) :
    (fresh G D a).card + 1 ≤
      (fresh G (insert x D) a).card + (fresh G D x).card := by
  have hsub : fresh G D a ∩ fresh G D x ⊆ (fresh G D x).erase a := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨((mem_fresh G).mp h1).1.ne.symm,h2⟩
  have hi := card_le_card hsub
  rw [card_erase_of_mem ha] at hi
  have hp := card_sdiff_add_card_inter (fresh G D a) (fresh G D x)
  have hxpos := card_pos.mpr ⟨a,ha⟩
  rw [fresh_expand G hx]
  omega

private theorem contact_dead_after_new_child {C D E : Finset V} {a : V}
    (hCD : Expands G C D) (hDE : Expands G D E)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (haD : a ∉ covered G D) (haE : a ∈ covered G E)
    (havoid : touching G C a ⊆ Eᶜ) :
    (dead G D).card + (touching G C a).card ≤ (dead G E).card := by
  have haC : a ∉ covered G C := fun h => haD (hCD.cover_subset h)
  have hsub : touching G C a ⊆ dead G E := by
    intro w hw
    exact (hCD.trans hDE).touching_dead haC haE hs
      (mem_sdiff.mpr ⟨hw,mem_compl.mp (havoid hw)⟩)
  have hdisj : Disjoint (dead G D) (touching G C a) := by
    rw [Finset.disjoint_left]
    intro w hw ht
    have hf := (mem_fresh G).mpr ⟨((mem_touching G).mp ht).1.symm,haD⟩
    rw [(mem_dead G).mp hw |>.2.2] at hf
    exact notMem_empty _ hf
  exact hDE.dead_count hsub hdisj


/-- A second-layer child with an old contact kills at least two old leaves
and pays off a deficit of at most two units. -/
theorem second_child_no_contacts {C : Finset V} {u r x a : V}
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hn : ¬ Progress G C) (hu : u ∉ covered G C) (hr : r ∈ touching G C u)
    (ht : ∀ w ∉ covered G C, 0 < (touching G C w).card → 2 ≤ (touching G C w).card)
    (hx : x ∈ fresh G C u) (ha : a ∈ fresh G (insert u (insert r C)) x)
    (hbudget : credit G C + 5 ≤ credit G (insert u (insert r C)) +
      3 * (fresh G (insert u (insert r C)) x).card)
    (hE : Expands G C (insert u (insert r C))) :
    touching G C a = ∅ := by
  by_contra hc
  let D := insert u (insert r C)
  have hxC := ((mem_fresh G).mp hx).2
  have haD := ((mem_fresh G).mp ha).2
  have haC := fun h => haD (hE.cover_subset h)
  have hxD : x ∈ covered G D := (mem_covered G).mpr
    (.inr ⟨u,by simp [D],((mem_fresh G).mp hx).1⟩)
  have hp := card_pos.mpr ⟨a,ha⟩
  have hF := (Expands.refl (G := G) D).step hxD hp
  have haE := expand_cover_fresh G hxD ha
  have hl := ht a haC (card_pos.mpr (ne_empty_iff_nonempty.mp hc))
  have havoid : touching G C a ⊆ (insert x D)ᶜ := by
    intro w hw
    obtain ⟨haw,hwC⟩ := (mem_touching G).mp hw
    have hwnc := fresh_not_core G ((mem_fresh G).mpr ⟨haw.symm,haC⟩)
    have hwu : w ≠ u := fun h => hu (h ▸ hwC)
    have hwx : w ≠ x := fun h => hxC (h ▸ hwC)
    have hwr : w ≠ r := by
      intro h
      have hf := fresh_singleton G ((mem_touching G).mp hr).1.symm hu
        (hs r ((mem_touching G).mp hr).2)
      have ham := (mem_fresh G).mpr ⟨h ▸ haw.symm,haC⟩
      rw [hf,mem_singleton] at ham
      apply haD
      rw [ham]
      exact sub_covered G D (mem_insert_self ..)
    exact mem_compl.mpr (by simp [D,hwu,hwx,hwr,hwnc])
  have hM := contact_dead_after_new_child G hE hF hs haD haE havoid
  have hN := covered_card_expand G hxD
  have hD := card_insert_expanded G hp
  have hCD := card_le_card hE.core_subset
  change C.card ≤ D.card at hCD
  change credit G C + 5 ≤ credit G D + 3 * (fresh G D x).card at hbudget
  have hAll := hE.trans hF
  dsimp only [D] at hD hN hM hbudget hCD hAll
  exact hn (hAll.progress (by omega) (by unfold credit at hbudget ⊢; omega))

/-- The two-contact rule reduces to a second layer of two or three
vertices. Each second-layer vertex meets at least two of the three
first-layer vertices. -/
theorem two_contact_layers {C : Finset V} {u r : V}
    (hd : ∀ w, 5 ≤ G.degree w)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hn : ¬ Progress G C) (hu : u ∉ covered G C) (hr : r ∈ touching G C u)
    (huT : (touching G C u).card = 2) (hdu : G.degree u = 5)
    (ht : ∀ w ∉ covered G C, 0 < (touching G C w).card → 2 ≤ (touching G C w).card) :
    let X := fresh G C u
    let D := insert u (insert r C)
    let A := X.biUnion (fresh G D)
    Expands G C D ∧ D.card = C.card + 2 ∧ credit G C - 1 ≤ credit G D ∧
    covered G D = covered G C ∪ insert u X ∧ X.card = 3 ∧
    (∀ x ∈ X, (fresh G D x).card = 2) ∧
    (∀ a ∈ A, touching G C a = ∅ ∧ touching G D a = X.filter (G.Adj a) ∧
      2 ≤ (touching G D a).card) ∧ 2 ≤ A.card ∧ A.card ≤ 3 := by
  let X := fresh G C u
  let D := insert u (insert r C)
  let A := X.biUnion (fresh G D)
  have ht' (w : V) (hw : w ∉ covered G C) (hh : 0 < (touching G C w).card) :
      (touching G C u).card ≤ (touching G C w).card := huT ▸ ht w hw hh
  obtain ⟨hE,hc,hcov,hcredit,hchildren⟩ := low_contact_star G hd hs hn hu hr
    (by omega) (by omega) hdu ht'
  change Expands G C D at hE
  change D.card = C.card + 2 at hc
  change covered G D = covered G C ∪ insert u X at hcov
  change credit G C + (3 - 2 * ((touching G C u).card : ℤ)) ≤ credit G D at hcredit
  rw [huT] at hcredit
  have hB : credit G C - 1 ≤ credit G D := by omega
  have hX : X.card = 3 := by
    have hpart := touching_partition G C u
    dsimp [X]
    omega
  have hsplit (x : V) (hx : x ∈ X) : (fresh G D x).card = 2 := by
    change (fresh G (insert u (insert r C)) x).card = 2
    exact (hchildren x hx).2.2.1.trans huT
  have hLayer (a : V) (ha : a ∈ A) : touching G C a = ∅ ∧
      touching G D a = X.filter (G.Adj a) ∧ 2 ≤ (touching G D a).card := by
    obtain ⟨x,hx,hxa⟩ := mem_biUnion.mp ha
    have haD := ((mem_fresh G).mp hxa).2
    have hxD : x ∈ covered G D := by simp [hcov,hx]
    have hp : 0 < (fresh G D x).card := by rw [hsplit x hx]; decide
    have he := (Expands.refl (G := G) D).step hxD hp
    have hc' := card_insert_expanded G hp
    have hg := (Expands.refl (G := G) D).step_gain hxD hp
    rw [hsplit x hx] at hg
    have haE := expand_cover_fresh G hxD hxa
    have ht0 := second_child_no_contacts G hs hn hu hr ht hx hxa
      (by have hf := hsplit x hx; change credit G C + 5 ≤ credit G D +
        3 * (fresh G D x).card; omega) hE
    have htD : touching G D a = X.filter (G.Adj a) := by
      ext w
      rw [mem_touching,mem_filter]
      refine ⟨fun ⟨hw,hcovw⟩ => ⟨?_,hw⟩,fun ⟨hw,hw'⟩ => ⟨hw',by simp [hcov,hw]⟩⟩
      rw [hcov,mem_union,mem_insert] at hcovw
      rcases hcovw with h | rfl | h
      · have hcontra := (mem_touching G).mpr ⟨hw,h⟩
        rw [ht0] at hcontra
        exact (notMem_empty _ hcontra).elim
      · exact (haD ((mem_covered G).mpr (.inr ⟨w,by simp [D],hw.symm⟩))).elim
      · exact h
    refine ⟨ht0,htD,?_⟩
    by_contra! htSmall
    have hsum := touching_partition G D a
    have h5 := hd a
    have hh := lost_at_most_siblings G hxD hxa
    rw [hsplit x hx] at hh
    have h3 : 3 ≤ (fresh G (insert x D) a).card := by omega
    have hp' : 0 < (fresh G (insert x D) a).card := by omega
    have hcg := card_insert_expanded G hp'
    have hgg := he.step_gain haE hp'
    exact hn ((hE.trans (he.step haE hp')).progress (by omega) (by omega))
  refine ⟨hE,hc,hB,hcov,hX,hsplit,hLayer,?_,?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < X.card)
    have hsub : fresh G D x ⊆ A :=
      fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩
    simpa only [hsplit x hx] using card_le_card hsub
  · let R (x a : V) := a ∈ fresh G D x
    have hb (a : V) (ha : a ∈ A) : 2 ≤ (X.bipartiteBelow R a).card := by
      obtain ⟨x,hx,hxa⟩ := mem_biUnion.mp ha
      have haD := ((mem_fresh G).mp hxa).2
      have he : X.bipartiteBelow R a = touching G D a := by
        rw [(hLayer a ha).2.1]
        ext w
        simp only [mem_bipartiteBelow,R,mem_filter,mem_fresh,haD,not_false_eq_true,and_true]
        exact and_congr_right (fun _ => ⟨Adj.symm,Adj.symm⟩)
      rw [he]
      exact (hLayer a ha).2.2
    have hc' (x : V) (hx : x ∈ X) : (A.bipartiteAbove R x).card ≤ 2 := by
      rw [← hsplit x hx]
      exact card_le_card (fun _ h => ((mem_bipartiteAbove _).mp h).2)
    have hcount := card_nsmul_le_card_nsmul' R (s := X) (t := A) (m := (2 : ℕ)) (n := (2 : ℕ)) hb hc'
    simp only [nsmul_eq_mul,hX] at hcount
    change A.card * 2 ≤ 3 * 2 at hcount
    change A.card ≤ 3
    omega

end ManyLeaves.Literature.GriggsWu
