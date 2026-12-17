module

public import ManyLeaves.External.KleitmanWest.Expansion
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Four times the auxiliary cost in Griggs–Wu, Section 3.
The number of boundary leaves is the covered order minus the core order. -/
def credit (C : Finset V) : ℤ :=
  3 * (covered G C).card + (dead G C).card - 7 * C.card

/-- Vertices already covered and adjacent to a vertex outside the partial tree. -/
def touching (C : Finset V) (v : V) : Finset V :=
  G.neighborFinset v ∩ covered G C

theorem mem_touching {C : Finset V} {u v : V} :
    u ∈ touching G C v ↔ G.Adj v u ∧ u ∈ covered G C := by
  simp [touching]

theorem touching_partition (C : Finset V) (v : V) :
    (fresh G C v).card + (touching G C v).card = G.degree v :=
  fresh_outside_partition G C v

theorem mem_fresh {C : Finset V} {u v : V} :
    u ∈ fresh G C v ↔ G.Adj v u ∧ u ∉ covered G C := by simp [fresh]

theorem mem_dead {C : Finset V} {v : V} :
    v ∈ dead G C ↔ v ∈ covered G C ∧ v ∉ C ∧ fresh G C v = ∅ := by
  simp only [dead, mem_filter, mem_sdiff, fresh, sdiff_eq_empty_iff_subset, and_assoc]

theorem touching_disjoint_dead {C : Finset V} {v : V} (hv : v ∉ covered G C) :
    Disjoint (dead G C) (touching G C v) := by
  rw [Finset.disjoint_left]
  intro w hw ha
  have hf := (mem_fresh G).mpr ⟨((mem_touching G).mp ha).1.symm, hv⟩
  rw [(mem_dead G).mp hw |>.2.2] at hf
  exact notMem_empty _ hf

/-- A sequence of expansions at covered vertices with a nonempty set of children. -/
inductive Expands : Finset V → Finset V → Prop
  | refl (C) : Expands C C
  | step {C D} (h : Expands C D) {v : V} (hv : v ∈ covered G D)
      (hf : 0 < (fresh G D v).card) : Expands C (insert v D)

namespace Expands

variable {G} {C D : Finset V}

theorem core_subset (h : Expands G C D) : C ⊆ D := by
  induction h with
  | refl => exact Subset.rfl
  | step _ _ _ ih => exact ih.trans (subset_insert ..)

theorem cover_subset (h : Expands G C D) : covered G C ⊆ covered G D :=
  covered_mono G h.core_subset

theorem dead_subset (h : Expands G C D) : dead G C ⊆ dead G D := by
  induction h with
  | refl => exact Subset.rfl
  | step _ _ hf ih => exact ih.trans (dead_subset_expand G hf)

theorem connected (h : Expands G C D) (hc : (G.induce (C : Set V)).Connected) :
    (G.induce (D : Set V)).Connected := by
  induction h with
  | refl => exact hc
  | step _ hv _ ih => exact connected_expand G ih hv

theorem dead_count (h : Expands G C D) {K : Finset V}
    (hK : K ⊆ dead G D) (hdisj : Disjoint (dead G C) K) :
    (dead G C).card + K.card ≤ (dead G D).card := by
  rw [← card_union_of_disjoint hdisj]
  exact card_le_card (union_subset h.dead_subset hK)

theorem new_cover_count (h : Expands G C D) {B : Finset V}
    (hB : B ⊆ covered G D) (hd : Disjoint (covered G C) B) :
    (covered G C).card + B.card ≤ (covered G D).card := by
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset h.cover_subset hB)

theorem trans {E : Finset V} (h : Expands G C D) (h' : Expands G D E) : Expands G C E := by
  induction h' with
  | refl => exact h
  | step _ hv hf ih => exact ih.step hv hf

end Expands

theorem card_insert_expanded {C : Finset V} {v : V} (hf : 0 < (fresh G C v).card) :
    (insert v C).card = C.card + 1 :=
  card_insert_of_notMem fun hv => Nat.not_lt_zero _ (fresh_card_zero G hv ▸ hf)

theorem fresh_expand {C : Finset V} {x : V} (hx : x ∈ covered G C) (v : V) :
    fresh G (insert x C) v = fresh G C v \ fresh G C x := by
  ext w
  rw [mem_fresh, covered_expand G hx]
  simp only [mem_fresh, mem_sdiff, mem_union]
  tauto

theorem expand_cover_fresh {C : Finset V} {x : V} (hx : x ∈ covered G C) :
    fresh G C x ⊆ covered G (insert x C) := by
  rw [covered_expand G hx]
  exact subset_union_right

theorem fresh_not_core {C : Finset V} {x y : V} (hf : y ∈ fresh G C x) : x ∉ C :=
  fun h => (mem_fresh G |>.mp hf).2 ((mem_covered G).mpr (.inr ⟨x,h,(mem_fresh G |>.mp hf).1⟩))

theorem exists_boundary_edge (hc : G.Connected) {C : Finset V}
    (hC : (G.induce (C : Set V)).Connected) (ht : covered G C ≠ univ) :
    ∃ x ∈ covered G C, ∃ y, y ∈ fresh G C x := by
  obtain ⟨r⟩ := hC.nonempty
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card
    (card_lt_card (ssubset_of_subset_of_ne (subset_univ _) ht))
  obtain ⟨p⟩ := hc r.val w
  obtain ⟨e, -, hx, hy⟩ := p.exists_boundary_dart (covered G C : Set V)
    (sub_covered G C r.property) hw
  exact ⟨e.fst, hx, e.snd, (mem_fresh G).mpr ⟨e.adj, hy⟩⟩

/-- A credit-preserving expansion that strictly enlarges the core. -/
def Progress (C : Finset V) : Prop :=
  ∃ D, Expands G C D ∧ C.card < D.card ∧ credit G C ≤ credit G D

theorem credit_terminal {C : Finset V} (h : covered G C = univ) :
    credit G C = 4 * (Fintype.card V : ℤ) - 8 * C.card := by
  have hd : dead G C = univ \ C := by ext v; simp [terminal_dead G h]
  simp only [credit, h, card_univ, hd, card_sdiff_of_subset (subset_univ C),
    Nat.cast_sub (card_le_univ C)]
  omega

theorem dead_of_fresh_subset {C D : Finset V} {v : V}
    (h : C ⊆ D) (hv : v ∈ covered G D) (hn : v ∉ D)
    (hf : fresh G C v ⊆ covered G D) : v ∈ dead G D := by
  refine (mem_dead G).mpr ⟨hv, hn, sdiff_eq_empty_iff_subset.mpr ?_⟩
  intro w hw
  by_cases hc : w ∈ covered G C
  · exact covered_mono G h hc
  · exact hf (mem_sdiff.mpr ⟨hw, hc⟩)

namespace Expands

variable {G} {C D : Finset V}

/-- Count new dead vertices among the old neighbors of one newly covered vertex. -/
theorem touching_dead {v : V} (h : Expands G C D) (hv : v ∉ covered G C)
    (hvD : v ∈ covered G D)
    (hs : ∀ r ∈ covered G C, (fresh G C r).card ≤ 1) :
    touching G C v \ D ⊆ dead G D := by
  intro w hw
  obtain ⟨ha, hwC⟩ := (mem_touching G).mp (mem_sdiff.mp hw).1
  apply dead_of_fresh_subset G h.core_subset (h.cover_subset hwC) (mem_sdiff.mp hw).2
  rw [fresh_singleton G ha.symm hv (hs w hwC)]
  exact singleton_subset_iff.mpr hvD

theorem step_gain (_h : Expands G C D) {v : V} (hv : v ∈ covered G D)
    (hf : 0 < (fresh G D v).card) :
    credit G D + 3 * (fresh G D v).card - 7 ≤ credit G (insert v D) := by
  have he : Expands G D (insert v D) := (Expands.refl (G := G) D).step hv hf
  have hd := card_le_card he.dead_subset
  have hcard := covered_card_expand G hv
  have hcore := card_insert_expanded G hf
  unfold credit
  omega

theorem progress (h : Expands G C D) (hc : C.card < D.card)
    (hg : credit G C ≤ credit G D) : Progress G C := ⟨D, h, hc, hg⟩

end Expands

theorem singleton_cover {C : Finset V} {r v : V} (hr : r ∈ covered G C)
    (hf : fresh G C r = {v}) : covered G (insert r C) = insert v (covered G C) := by
  rw [covered_expand G hr, hf, union_singleton]

/-- The initial star gives at least 11 units. On odd orders a vertex of
degree at least six exists by the degree-sum formula and gives at least 14. -/
theorem initial_star (hc : G.Connected) (hd : ∀ v, 5 ≤ G.degree v) :
    ∃ r : V, 11 ≤ credit G {r} ∧ (Odd (Fintype.card V) → 14 ≤ credit G {r}) := by
  have star (r : V) : 3 * (G.degree r : ℤ) - 4 ≤ credit G {r} := by
    have hcard : (covered G {r}).card = G.degree r + 1 := by
      rw [covered_singleton, card_insert_of_notMem (G.notMem_neighborFinset_self r),
        G.card_neighborFinset_eq_degree]
    simp only [credit, hcard, card_singleton]
    omega
  by_cases h : ∃ r, 6 ≤ G.degree r
  · obtain ⟨r, hr⟩ := h
    exact ⟨r, by have := star r; omega, fun _ => by have := star r; omega⟩
  push Not at h
  have he : ∀ r, G.degree r = 5 := fun r => by have := hd r; have := h r; omega
  have hs := G.sum_degrees_eq_twice_card_edges
  simp [he] at hs
  obtain ⟨r⟩ := hc.nonempty
  refine ⟨r, by have := star r; rw [he] at this; omega, ?_⟩
  rintro ⟨k, hk⟩
  omega

end ManyLeaves.Literature.GriggsWu
