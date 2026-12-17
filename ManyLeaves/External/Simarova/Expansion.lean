module

public import ManyLeaves.External.GriggsWu.Expansion
import Mathlib.Tactic.Linarith

@[expose] public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (Expands touching mem_touching touching_partition mem_fresh
  touching_disjoint_dead dead_of_fresh_subset singleton_cover card_insert_expanded)

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Five times Simarova's potential, with leaves counted by the covered vertices
that have not been expanded. -/
def credit (C : Finset V) : ℤ := 3 * (covered G C).card + (dead G C).card - 8 * C.card

/-- An expansion that covers new vertices and preserves Simarova's potential. -/
def Progress (C : Finset V) : Prop :=
  ∃ D, Expands G C D ∧ (covered G C).card < (covered G D).card ∧ credit G C ≤ credit G D

theorem progress_of_counts {C D : Finset V} (h : Expands G C D) {n k m : ℕ}
    (hn : 0 < n) (hN : (covered G C).card + n ≤ (covered G D).card)
    (hK : D.card ≤ C.card + k) (hM : (dead G C).card + m ≤ (dead G D).card)
    (hg : 8 * k ≤ 3 * n + m) : Progress G C := by
  refine ⟨D,h,by omega,?_⟩
  unfold credit
  omega

/-- Iterating potential-preserving expansions terminates because each
such expansion strictly increases the number of covered vertices. -/
theorem exists_maximal_credit_extension (C : Finset V) :
    ∃ D : Finset V, Expands G C D ∧ credit G C ≤ credit G D ∧ ¬ Progress G D := by
  induction C using (measure fun C : Finset V => Fintype.card V - (covered G C).card).wf.induction with
  | h C ih =>
    by_cases h : Progress G C
    · obtain ⟨D, hCD, hlt, hcredit⟩ := h
      have hle := card_le_univ (covered G D)
      obtain ⟨E, hDE, hgain, hstop⟩ := ih D (by
        change Fintype.card V - (covered G D).card < Fintype.card V - (covered G C).card
        omega)
      exact ⟨E, hCD.trans hDE, hcredit.trans hgain, hstop⟩
    · exact ⟨C, Expands.refl C, le_rfl, h⟩

/-- The potential of the initial star in Section 2.1. -/
theorem initial_credit (r : V) (hr : 6 ≤ G.degree r) : 13 ≤ credit G {r} := by
  rw [credit, covered_singleton, card_insert_of_notMem (G.notMem_neighborFinset_self r),
    G.card_neighborFinset_eq_degree, card_singleton]
  omega

/-- At completion, every unexpanded vertex is dead. -/
theorem terminal_credit {C : Finset V} (h : covered G C = univ) :
    credit G C = 4 * (Fintype.card V : ℤ) - 9 * C.card := by
  have hD : dead G C = univ \ C := by ext v; simp [terminal_dead G h]
  simp only [credit, h, card_univ, hD, card_sdiff_of_subset (subset_univ C),
    Nat.cast_sub (card_le_univ C)]
  omega

/-- Simarova's final charge count in Section 6. The auxiliary classes have sizes
`x`, `y` and `z`, so the loss is at most two sevenths of the graph's order
in the scaled potential. -/
theorem leaf_bound_of_terminal {C : Finset V}
    (hC : (G.induce (C : Set V)).Connected) (hcov : covered G C = univ)
    [Nontrivial V] {x y z : ℕ}
    (hcredit : -(2 * (y : ℤ) + z) ≤ credit G C)
    (hsize : 3 * x + 4 * y + 5 * z ≤ Fintype.card V)
    (hcount : 2 * y + z ≤ 2 * x) :
    HasLeafBound G ((11 / 21 : ℚ) * Fintype.card V) := by
  have hdom : IsConnectedDominating G C :=
    ⟨hC,fun v => (mem_covered G).mp (hcov.symm ▸ mem_univ v)⟩
  obtain ⟨F,hFG,hF,hL⟩ := tree_of_connected_dominating G C hdom
  refine ⟨F,hFG,hF,?_⟩
  rw [terminal_credit G hcov] at hcredit
  have hbound : 11 * Fintype.card V ≤ 21 * (Fintype.card V - C.card) := by
    have := card_le_univ C
    omega
  have hleaves : 11 * Fintype.card V ≤ 21 * leafCount F := by omega
  have hrat : 11 * (Fintype.card V : ℚ) ≤ 21 * (leafCount F : ℚ) := by
    exact_mod_cast hleaves
  linarith only [hrat]

/-- The expansion of a covered vertex with at least three outside neighbors
(Section 2.3). -/
theorem three_children {C : Finset V} {r : V} (hr : r ∈ covered G C)
    (hk : 3 ≤ (fresh G C r).card) : Progress G C := by
  have hp : 0 < (fresh G C r).card := by omega
  have h := (Expands.refl (G := G) C).step hr hp
  exact progress_of_counts G h (m := 0) hp (covered_card_expand G hr).ge
    (card_insert_expanded G hp).le (by simpa using card_le_card h.dead_subset) (by omega)

theorem outside_star_cover {C : Finset V} {r a : V} (hr : r ∈ covered G C)
    (ha : a ∈ fresh G C r) :
    covered G (insert a (insert r C)) = covered G C ∪ (fresh G C r ∪ fresh G C a) := by
  have ha' : a ∈ covered G (insert r C) := by
    rw [covered_expand G hr]
    exact mem_union_right _ ha
  rw [covered_expand G ha', covered_expand G hr, GriggsWu.fresh_expand G hr,
    union_assoc, union_sdiff_self_eq_union]

/-- A boundary edge supplies the parent for a star centered outside the covered set.
The star's gain is computed from the union of the two sets of new vertices. -/
theorem outside_star_counts {C : Finset V} {r a : V} (hr : r ∈ covered G C)
    (ha : a ∈ fresh G C r) (hpos : 0 < (fresh G (insert r C) a).card) :
    let D := insert a (insert r C)
    Expands G C D ∧ D.card = C.card + 2 ∧
      (covered G D).card = (covered G C).card + (fresh G C r ∪ fresh G C a).card := by
  have hrp := card_pos.mpr ⟨a,ha⟩
  have ha' : a ∈ covered G (insert r C) := by
    rw [covered_expand G hr]
    exact mem_union_right _ ha
  refine ⟨((Expands.refl C).step hr hrp).step ha' hpos, ?_, ?_⟩
  · rw [card_insert_expanded G hpos, card_insert_expanded G hrp]
  · rw [outside_star_cover G hr ha, card_union_of_disjoint]
    exact disjoint_union_right.mpr ⟨disjoint_sdiff_self_right,
      disjoint_sdiff_self_right⟩

/-- Sections 2.3–2.4. With no potential-preserving expansion, a vertex
adjacent to the covered set has at most three neighbors outside it. -/
theorem outside_degree_le_three {C : Finset V} (hd : ∀ v, 6 ≤ G.degree v)
    (hn : ¬ Progress G C) {a : V} (ha : a ∉ covered G C)
    (ht : 0 < (touching G C a).card) : (fresh G C a).card ≤ 3 := by
  have htwo (r : V) (hr : r ∈ covered G C) : (fresh G C r).card ≤ 2 := by
    by_contra! h
    exact hn (three_children G hr h)
  obtain ⟨r,hr⟩ := card_pos.mp ht
  obtain ⟨har,hrC⟩ := (mem_touching G).mp hr
  have har' := (mem_fresh G).mpr ⟨har.symm,ha⟩
  have hself : a ∉ fresh G C a := fun h => ((mem_fresh G).mp h).1.ne rfl
  by_contra! hfour
  have stepCounts (r : V) (hrC : r ∈ covered G C) (har' : a ∈ fresh G C r) :=
    outside_star_counts G hrC har' (by
      rw [GriggsWu.fresh_expand G hrC]
      have hb := card_sdiff_add_card_inter (fresh G C a) (fresh G C r)
      have hle := card_le_card (inter_subset_right (s₁ := fresh G C a) (s₂ := fresh G C r))
      have := htwo r hrC
      omega)
  obtain ⟨he,hcore,hcov⟩ := stepCounts r hrC har'
  have hlarge (r : V) (hrC : r ∈ covered G C) (har' : a ∈ fresh G C r)
      (hbig : 6 ≤ (fresh G C r ∪ fresh G C a).card) : Progress G C := by
    obtain ⟨hex,hk,hs⟩ := stepCounts r hrC har'
    exact progress_of_counts G hex (m := 0) (by omega) hs.ge hk.le
      (by simpa using card_le_card hex.dead_subset) (by omega)
  have hsmall : ∀ w ∈ touching G C a, fresh G C w ⊆ insert a (fresh G C a) := by
    intro w hw v hv
    by_contra hv'
    obtain ⟨haw,hwC⟩ := (mem_touching G).mp hw
    have haw' := (mem_fresh G).mpr ⟨haw.symm,ha⟩
    have hsubset : insert v (insert a (fresh G C a)) ⊆ fresh G C w ∪ fresh G C a := by
      simp only [insert_subset_iff]
      exact ⟨mem_union_left _ hv,mem_union_left _ haw',subset_union_right⟩
    have hcard := card_le_card hsubset
    rw [card_insert_of_notMem hv', card_insert_of_notMem hself] at hcard
    exact hn (hlarge w hwC haw' (by omega))
  have hunion : insert a (fresh G C a) ⊆ fresh G C r ∪ fresh G C a := by
    exact insert_subset_iff.mpr ⟨mem_union_left _ har',subset_union_right⟩
  have hcard := card_le_card hunion
  rw [card_insert_of_notMem hself] at hcard
  by_cases hbig : 6 ≤ (fresh G C r ∪ fresh G C a).card
  · exact hn (hlarge r hrC har' hbig)
  have hdeg := hd a
  have hpart := touching_partition G C a
  have htwoTouch : 1 < (touching G C a).card := by omega
  obtain ⟨w,hw⟩ := card_pos.mp (by rw [card_erase_of_mem hr]; omega :
    0 < ((touching G C a).erase r).card)
  obtain ⟨hwr,hw⟩ := mem_erase.mp hw
  obtain ⟨haw,hwC⟩ := (mem_touching G).mp hw
  have hwD : w ∈ dead G (insert a (insert r C)) := by
    apply dead_of_fresh_subset G he.core_subset (he.cover_subset hwC)
    · simp only [mem_insert, not_or]
      exact ⟨fun e => ha (e ▸ hwC),hwr,GriggsWu.fresh_not_core G
        ((mem_fresh G).mpr ⟨haw.symm,ha⟩)⟩
    · apply (hsmall w hw).trans
      rw [outside_star_cover G hrC har']
      exact hunion.trans subset_union_right
  have hd1 := he.dead_count (singleton_subset_iff.mpr hwD)
    ((disjoint_singleton_right).mpr fun h => (Finset.disjoint_left.mp
      (touching_disjoint_dead G ha) h hw))
  exact hn (progress_of_counts G he (n := 5) (k := 2) (m := 1)
    (by decide) (by omega) hcore.le (by simpa using hd1) (by decide))

end ManyLeaves.Literature.Simarova
