module

public import ManyLeaves.External.KleitmanWest.Bounds
public import ManyLeaves.External.KleitmanWest.Expansion
import Mathlib.Tactic.Linarith

public section
open Finset SimpleGraph

namespace ManyLeaves.Literature.KleitmanWest

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The degree-four augmentation potential, `4L + M - 2N`. -/
def degreeFourCredit (C : Finset V) : ℤ :=
  2 * (covered G C).card + (dead G C).card - 4 * C.card

/-! ### Expansion rules and credit -/

private theorem credit_expand {C : Finset V} {x : V} (hx : x ∈ covered G C)
    (hp : 0 < (fresh G C x).card) :
    degreeFourCredit G (insert x C) = degreeFourCredit G C +
      2 * (fresh G C x).card - 4 + (dead G (insert x C)).card - (dead G C).card := by
  have hxc : x ∉ C := fun h => Nat.not_lt_zero _ (fresh_card_zero G h ▸ hp)
  simp only [degreeFourCredit, covered_card_expand G hx, card_insert_of_notMem hxc,
    Nat.cast_add, Nat.cast_one]
  omega

private theorem credit_terminal {C : Finset V} (h : covered G C = univ) :
    degreeFourCredit G C = 3 * (Fintype.card V : ℤ) - 5 * C.card := by
  have hd : dead G C = univ \ C := by ext v; simp [terminal_dead G h]
  simp only [degreeFourCredit, h, card_univ, hd, card_sdiff_of_subset (subset_univ C),
    Nat.cast_sub (card_le_univ C)]
  omega

private theorem terminal_new_dead {C : Finset V} {x : V}
    (hp : 0 < (fresh G C x).card) (ht : covered G (insert x C) = univ) :
    (dead G C).card + (fresh G C x).card ≤ (dead G (insert x C)).card := by
  apply dead_gain G hp (fresh_dead_of_terminal G ht)
  exact Finset.disjoint_left.mpr fun w hw hf =>
    (mem_sdiff.mp hf).2 (mem_sdiff.mp (mem_filter.mp hw).1).1

/-- An admissible increase of the expanded core, with the extra credit needed
when the enlarged core covers the graph. -/
structure DegreeFourProgress (C D : Finset V) : Prop where
  connected : (G.induce (D : Set V)).Connected
  grows : C.card < D.card
  credit : degreeFourCredit G C ≤ degreeFourCredit G D
  terminal : covered G D = univ → degreeFourCredit G C + 2 ≤ degreeFourCredit G D

private theorem grow_card {C : Finset V} {x : V} (hp : 0 < (fresh G C x).card) :
    (insert x C).card = C.card + 1 :=
  card_insert_of_notMem (fun h => Nat.not_lt_zero _ (fresh_card_zero G h ▸ hp))

/-- O1, expanding a leaf with at least two outside neighbors. -/
theorem degreeFour_O1 {C : Finset V} {x : V} (hc : (G.induce (C : Set V)).Connected)
    (hx : x ∈ covered G C) (hf : 2 ≤ (fresh G C x).card) :
    DegreeFourProgress G C (insert x C) := by
  have hp : 0 < (fresh G C x).card := by omega
  have hd := card_le_card (dead_subset_expand G hp)
  have he := credit_expand G hx hp
  refine ⟨connected_expand G hc hx, by rw [grow_card G hp]; omega, by omega, ?_⟩
  intro ht
  have hd' := terminal_new_dead G hp ht
  omega

private theorem mem_fresh {C : Finset V} {x y : V} :
    y ∈ fresh G C x ↔ G.Adj x y ∧ y ∉ covered G C := by
  simp [fresh, G.mem_neighborFinset]

private theorem mem_dead {C : Finset V} {x : V} :
    x ∈ dead G C ↔ x ∈ covered G C ∧ x ∉ C ∧ fresh G C x = ∅ := by
  simp only [dead, mem_filter, mem_sdiff, fresh, sdiff_eq_empty_iff_subset, and_assoc]

private theorem adj_covered_not_core {C : Finset V} {x y : V}
    (ha : G.Adj x y) (hy : y ∉ covered G C) : x ∉ C :=
  fun hx => hy ((mem_covered G).mpr (.inr ⟨x,hx,ha⟩))

private theorem fresh_subset_of_subset {C D : Finset V} (h : C ⊆ D) (x : V) :
    fresh G D x ⊆ fresh G C x := sdiff_subset_sdiff_right _ (covered_mono G h)

private theorem fresh_after_singleton {C : Finset V} {x y : V} (hx : x ∈ covered G C)
    (hf : fresh G C x = {y}) (z : V) :
    fresh G (insert x C) z = (fresh G C z).erase y := by
  rw [fresh, covered_expand G hx, hf]
  ext v
  simp only [mem_sdiff, mem_union, mem_singleton, not_or, mem_erase, fresh]
  tauto

private theorem singleton_expansion {C : Finset V} {x y : V} (hx : x ∈ covered G C)
    (hf : fresh G C x = {y}) :
    covered G (insert x C) = insert y (covered G C) := by
  rw [covered_expand G hx,hf,union_singleton]

@[expose] def touching (C : Finset V) (y : V) : Finset V := G.neighborFinset y ∩ covered G C

private theorem touching_partition (C : Finset V) (y : V) :
    (fresh G C y).card + (touching G C y).card = G.degree y :=
  fresh_outside_partition G C y

private theorem killed_by_singleton {C : Finset V} {x y : V} (hx : x ∈ covered G C)
    (hf : fresh G C x = {y}) (z : V) (hz : z ∈ covered G C) (hzx : z ≠ x)
    (hzf : fresh G C z = {y}) : z ∈ dead G (insert x C) := by
  have hp : 0 < (fresh G C z).card := by simp [hzf]
  have hzC : z ∉ C := fun h => Nat.not_lt_zero _ (fresh_card_zero G h ▸ hp)
  refine (mem_dead G).mpr ⟨covered_mono G (subset_insert ..) hz, by simp [hzx,hzC], ?_⟩
  simp [fresh_after_singleton G hx hf, hzf]

private theorem singleton_neighbor_gain {C : Finset V} {x y : V}
    (hy : y ∉ covered G C) (hx : x ∈ touching G C y)
    (hsmall : ∀ z ∈ covered G C, (fresh G C z).card ≤ 1) :
    fresh G C x = {y} ∧ (dead G C).card + ((touching G C y).card - 1) ≤
      (dead G (insert x C)).card := by
  have touch (v : V) (hv : v ∈ touching G C y) : fresh G C v = {y} :=
    fresh_singleton G ((G.mem_neighborFinset ..).mp (mem_inter.mp hv).1).symm hy
      (hsmall _ (mem_inter.mp hv).2)
  have hf := touch x hx
  have hp : 0 < (fresh G C x).card := by simp [hf]
  have hk : (touching G C y).erase x ⊆ dead G (insert x C) := by
    intro z hz
    obtain ⟨hne, hz⟩ := mem_erase.mp hz
    exact killed_by_singleton G (mem_inter.mp hx).2 hf z (mem_inter.mp hz).2 hne (touch z hz)
  have hd : Disjoint (dead G C) (touching G C y) :=
    Finset.disjoint_left.mpr fun z hz ht => by
      have hh := (mem_dead G).mp hz |>.2.2
      rw [touch z ht] at hh
      simp at hh
  exact ⟨hf, by simpa only [card_erase_of_mem hx] using dead_gain G hp hk (hd.mono_right (erase_subset ..))⟩

/-- O2, adding an outside vertex adjacent to at least three covered vertices
when every old boundary vertex has at most one outside neighbor. -/
theorem degreeFour_O2 {C : Finset V} {x y : V}
    (hc : (G.induce (C : Set V)).Connected) (hx : x ∈ touching G C y)
    (hy : y ∉ covered G C) (ht : 3 ≤ (touching G C y).card)
    (hsmall : ∀ z ∈ covered G C, (fresh G C z).card ≤ 1) (hd : 4 ≤ G.degree y) :
    DegreeFourProgress G C (insert x C) := by
  have hxB := (mem_inter.mp hx).2
  obtain ⟨hf,hgain⟩ := singleton_neighbor_gain G hy hx hsmall
  have hp : 0 < (fresh G C x).card := by simp [hf]
  have he := credit_expand G hxB hp
  rw [hf,card_singleton,Nat.cast_one] at he
  refine ⟨connected_expand G hc hxB, by rw [grow_card G hp]; omega, by omega, ?_⟩
  intro hterm
  let A := touching G C y
  have hA : A.card = G.degree y := by
    have hbox := singleton_expansion G hxB hf
    rw [hterm] at hbox
    unfold A touching
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    apply inter_eq_left.mpr
    intro v hv
    have hm : v ∈ insert y (covered G C) := hbox ▸ mem_univ v
    exact (mem_insert.mp hm).resolve_left (fun h => G.notMem_neighborFinset_self y (h ▸ hv))
  have hA' : 4 ≤ A.card := hA.symm ▸ hd
  have hY : y ∈ dead G (insert x C) := fresh_dead_of_terminal G hterm (by simp [hf])
  have hDis : Disjoint (dead G C) A := by
    apply Finset.disjoint_left.mpr
    intro z hz hzA
    have hzadj := ((G.mem_neighborFinset ..).mp (mem_inter.mp hzA).1).symm
    have h := (mem_dead G).mp hz |>.2.2
    have hm := (mem_fresh G).mpr ⟨hzadj,hy⟩
    rw [h] at hm
    exact notMem_empty _ hm
  have hsep : Disjoint (dead G C) (insert y (A.erase x)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hh
    rcases mem_insert.mp hh with rfl | hh
    · exact hy ((mem_dead G).mp hz).1
    · exact Finset.disjoint_left.mp hDis hz (erase_subset _ _ hh)
  have hnew : A.erase x ⊆ dead G (insert x C) := by
    intro z hz
    obtain ⟨hne,hzA⟩ := mem_erase.mp hz
    have hzB := (mem_inter.mp hzA).2
    have hzadj := ((G.mem_neighborFinset ..).mp (mem_inter.mp hzA).1).symm
    exact killed_by_singleton G hxB hf z hzB hne (fresh_singleton G hzadj hy (hsmall z hzB))
  have hyA : y ∉ A := fun h => G.notMem_neighborFinset_self y (mem_inter.mp h).1
  have hlast := dead_gain G hp (insert_subset hY hnew) hsep
  rw [card_insert_of_notMem (fun h => hyA (erase_subset _ _ h)), card_erase_of_mem hx] at hlast
  dsimp only [A] at hA' hlast
  omega

/-- O3, following an expansion with one outside neighbor by expanding that
neighbor when it can add at least three vertices. -/
theorem degreeFour_O3 {C : Finset V} {x y : V}
    (hc : (G.induce (C : Set V)).Connected) (hx : x ∈ covered G C)
    (hf : fresh G C x = {y}) (hg : 3 ≤ (fresh G C y).card) :
    DegreeFourProgress G C (insert y (insert x C)) := by
  let C' := insert x C
  have hp : 0 < (fresh G C x).card := by simp [hf]
  have hy : y ∈ covered G C' := singleton_expansion G hx hf |>.symm ▸ mem_insert_self ..
  have hs : fresh G C' y = fresh G C y := by
    rw [fresh_after_singleton G hx hf, erase_eq_of_notMem]
    exact fun h => G.notMem_neighborFinset_self y (mem_sdiff.mp h).1
  have hy' : 0 < (fresh G C' y).card := by rw [hs]; omega
  have he := credit_expand G hx hp
  rw [hf,card_singleton,Nat.cast_one] at he
  change degreeFourCredit G (insert x C) = _ at he
  have hdead := card_le_card (dead_subset_expand G hp)
  have he' := credit_expand G hy hy'
  rw [hs] at he'
  have hdead' := card_le_card (dead_subset_expand G hy')
  dsimp only [C'] at he' hdead'
  refine ⟨connected_expand G (connected_expand G hc hx) hy, ?_, by omega, ?_⟩
  · rw [grow_card G hy', show C'.card = C.card + 1 from grow_card G hp]
    omega
  · intro h
    have h := terminal_new_dead G hy' h
    rw [hs] at h
    dsimp only [C'] at h
    omega


/-! ### Live principal sequences -/

/-- The initial expansion in a live principal sequence. The two old
neighbors of its new vertex have no other outside neighbors. -/
structure DegreeFourStart (C : Finset V) (x b y : V) : Prop where
  distinct : b ≠ x
  expand_mem : x ∈ covered G C
  other_mem : b ∈ covered G C
  expand_fresh : fresh G C x = {y}
  other_fresh : fresh G C b = {y}

/-- The live principal sequences of Kleitman–West. After the initial
expansion, each step expands a newly covered vertex and adds two vertices. -/
inductive DegreeFourLive (C : Finset V) (x : V) : Finset V → Prop
  | start : DegreeFourLive C x (insert x C)
  | step {D : Finset V} {z : V} : DegreeFourLive C x D →
      z ∈ covered G D → z ∉ covered G C → (fresh G D z).card = 2 →
      DegreeFourLive C x (insert z D)

namespace DegreeFourLive

variable {G} {C D : Finset V} {x b y : V}

theorem subset (h : DegreeFourLive G C x D) : insert x C ⊆ D := by
  induction h with
  | start => exact Subset.rfl
  | step _ _ _ _ ih => exact ih.trans (subset_insert ..)

theorem core_inter (h : DegreeFourLive G C x D) (hx : x ∈ covered G C) :
    D ∩ covered G C = insert x C :=
  by
    refine Finset.Subset.antisymm (fun z hz => ?_) (subset_inter h.subset ?_)
    · induction h with
      | start => exact (mem_inter.mp hz).1
      | step _ _ hf _ ih =>
        obtain ⟨hz, hzC⟩ := mem_inter.mp hz
        rcases mem_insert.mp hz with rfl | hz
        · exact (hf hzC).elim
        · exact ih (mem_inter.mpr ⟨hz, hzC⟩)
    · exact insert_subset hx (sub_covered G C)

private theorem invariants (h : DegreeFourLive G C x D) (hs : DegreeFourStart G C x b y)
    (hc : (G.induce (C : Set V)).Connected) :
    (G.induce (D : Set V)).Connected ∧ C.card < D.card ∧
    (covered G D).card + 2 * C.card + 1 = (covered G C).card + 2 * D.card ∧
    insert b (dead G C) ⊆ dead G D := by
  induction h with
  | start =>
    have hp : 0 < (fresh G C x).card := by simp [hs.expand_fresh]
    have hd := covered_card_expand G hs.expand_mem
    rw [hs.expand_fresh, card_singleton] at hd
    have hcard := grow_card G hp
    exact ⟨connected_expand G hc hs.expand_mem, by omega, by omega,
      insert_subset (killed_by_singleton G hs.expand_mem hs.expand_fresh _ hs.other_mem
        hs.distinct hs.other_fresh) (dead_subset_expand G hp)⟩
  | @step D z _ hz _ hf ih =>
    have hp : 0 < (fresh G D z).card := by omega
    have hcard := grow_card G hp
    have hd := covered_card_expand G hz
    rw [hf] at hd
    exact ⟨connected_expand G ih.1 hz, by omega, by have := ih.2.2.1; omega,
      ih.2.2.2.trans (dead_subset_expand G hp)⟩

theorem alive_old (h : DegreeFourLive G C x D) {z : V} (hz : z ∈ covered G C)
    (hx : x ∈ covered G C) (hzx : z ≠ x) (hzC : z ∉ C) : z ∉ D := by
  intro hzD
  have hm : z ∈ D ∩ covered G C := mem_inter.mpr ⟨hzD, hz⟩
  rw [h.core_inter hx] at hm
  simp [hzx, hzC] at hm

theorem protected_card (hs : DegreeFourStart G C x b y) :
    (insert b (dead G C)).card = (dead G C).card + 1 := by
  apply card_insert_of_notMem
  intro hb
  have hh := (mem_dead G).mp hb |>.2.2
  simp [hs.other_fresh] at hh

/-- The new leaves remaining after the live sequence. -/
@[expose] def newLeaves (G : SimpleGraph V) [DecidableRel G.Adj] (C D : Finset V) : Finset V :=
  covered G D \ (covered G C ∪ D)

theorem mem_newLeaves {z : V} :
    z ∈ newLeaves G C D ↔ z ∈ covered G D ∧ z ∉ covered G C ∧ z ∉ D := by
  simp [newLeaves, not_or]

theorem newLeaves_card (h : DegreeFourLive G C x D) (hs : DegreeFourStart G C x b y) :
    (newLeaves G C D).card + C.card = D.card := by
  induction h with
  | start =>
    have hy : y ∉ covered G C := (mem_fresh G).mp (by simp [hs.expand_fresh] : y ∈ fresh G C x) |>.2
    have hsub : insert x C ⊆ covered G C := insert_subset hs.expand_mem (sub_covered G C)
    have he : newLeaves G C (insert x C) = {y} := by
      rw [newLeaves, singleton_expansion G hs.expand_mem hs.expand_fresh, union_eq_left.mpr hsub]
      ext v
      simp only [mem_sdiff, mem_insert, mem_singleton]
      grind
    have hp : 0 < (fresh G C x).card := by simp [hs.expand_fresh]
    rw [he, card_singleton, grow_card G hp]
    omega
  | @step D z h hz hout hf ih =>
    have hp : 0 < (fresh G D z).card := by omega
    have hzD : z ∉ D := fun h => Nat.not_lt_zero _ (fresh_card_zero G h ▸ hp)
    have hzL : z ∈ newLeaves G C D := mem_newLeaves.mpr ⟨hz, hout, hzD⟩
    have hCD : C ⊆ D := (subset_insert x C).trans h.subset
    have he : newLeaves G C (insert z D) = (newLeaves G C D).erase z ∪ fresh G D z := by
      ext v
      have hvfresh (h : v ∈ fresh G D z) : v ∉ covered G D := ((mem_fresh G).mp h).2
      have hvold (h : v ∉ covered G D) : v ∉ covered G C := fun hv => h (covered_mono G hCD hv)
      have hvD (h : v ∉ covered G D) : v ∉ D := fun hv => h (sub_covered G D hv)
      rw [mem_newLeaves, covered_expand G hz]
      simp only [mem_union, mem_erase, mem_newLeaves, mem_insert, not_or]
      grind
    rw [he, card_union_of_disjoint, card_erase_of_mem hzL, hf, grow_card G hp]
    · have hpos := card_pos.mpr ⟨z, hzL⟩
      omega
    · exact Finset.disjoint_left.mpr fun v hv hw =>
        ((mem_fresh G).mp hw).2 (mem_newLeaves.mp (erase_subset _ _ hv)).1

end DegreeFourLive

private theorem live_credit {C D : Finset V} {x b y : V}
    (h : DegreeFourLive G C x D) (hs : DegreeFourStart G C x b y)
    (hc : (G.induce (C : Set V)).Connected) :
    degreeFourCredit G D = degreeFourCredit G C - 2 +
      (dead G D).card - (dead G C).card := by
  have hcard := (h.invariants hs hc).2.2.1
  unfold degreeFourCredit
  omega

private theorem live_dead_gain {C D E F : Finset V} {x b y : V}
    (h : DegreeFourLive G C x D) (hs : DegreeFourStart G C x b y)
    (hc : (G.induce (C : Set V)).Connected) (hE : dead G D ⊆ dead G E)
    (hF : F ⊆ dead G E) (hdis : Disjoint (insert b (dead G C)) F) :
    (dead G C).card + 1 + F.card ≤ (dead G E).card := by
  have hp := (h.invariants hs hc).2.2.2.trans hE
  have hn := card_le_card (union_subset hp hF)
  rwa [card_union_of_disjoint hdis, DegreeFourLive.protected_card hs] at hn

private theorem live_new_disjoint {C D : Finset V} {b y x : V}
    (hs : DegreeFourStart G C x b y) :
    Disjoint (insert b (dead G C)) (DegreeFourLive.newLeaves G C D) := by
  apply Finset.disjoint_left.mpr
  intro z hz hL
  have hout := (DegreeFourLive.mem_newLeaves.mp hL).2.1
  rcases mem_insert.mp hz with rfl | hz
  · exact hout hs.other_mem
  · exact hout ((mem_dead G).mp hz).1

private theorem live_O4_kill {C D : Finset V} {x b y z w : V}
    (h : DegreeFourLive G C x D) (hs : DegreeFourStart G C x b y)
    (hsmall : ∀ v ∈ covered G C, (fresh G C v).card ≤ 1)
    (hz : z ∈ covered G C) (hwD : w ∈ covered G D) (hwC : w ∉ covered G C)
    (hwy : w ≠ y) (ha : G.Adj z w) :
    z ∈ dead G D ∧ z ∉ insert b (dead G C) := by
  have hf := fresh_singleton G ha hwC (hsmall z hz)
  have hzx : z ≠ x := by
    rintro rfl
    rw [hs.expand_fresh] at hf
    exact hwy (Finset.singleton_injective hf.symm)
  have hzb : z ≠ b := by
    rintro rfl
    rw [hs.other_fresh] at hf
    exact hwy (Finset.singleton_injective hf.symm)
  have hzD := h.alive_old hz hs.expand_mem hzx (adj_covered_not_core G ha hwC)
  refine ⟨(mem_dead G).mpr ⟨covered_mono G ((subset_insert x C).trans h.subset) hz, hzD, ?_⟩, ?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hv' := fresh_subset_of_subset G ((subset_insert x C).trans h.subset) z hv
    rw [hf,mem_singleton] at hv'
    exact ((mem_fresh G).mp hv).2 (hv'.symm ▸ hwD)
  · simp only [mem_insert, not_or]
    refine ⟨hzb, fun h => ?_⟩
    have he := (mem_dead G).mp h |>.2.2
    simp [hf] at he

private theorem live_terminal {C D : Finset V} {x b y : V}
    (h : DegreeFourLive G C x D) (hs : DegreeFourStart G C x b y)
    (hc : (G.induce (C : Set V)).Connected)
    (hsmall : ∀ v ∈ covered G C, (fresh G C v).card ≤ 1)
    (hd : ∀ v, 4 ≤ G.degree v) (hsteps : C.card + 2 ≤ D.card)
    (ht : covered G D = univ) :
    degreeFourCredit G C + 2 ≤ degreeFourCredit G D := by
  let W := DegreeFourLive.newLeaves G C D
  have hW := h.newLeaves_card hs
  change W.card + C.card = D.card at hW
  have hdead : W ⊆ dead G D := fun _ hz =>
    (terminal_dead G ht).mpr (DegreeFourLive.mem_newLeaves.mp hz).2.2
  have hdis : Disjoint (insert b (dead G C)) W := live_new_disjoint G hs
  have he := live_credit G h hs hc
  by_cases hm : 3 ≤ W.card
  · have hn := live_dead_gain G h hs hc Subset.rfl hdead hdis
    omega
  · obtain ⟨w, hw, hwy⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({y} : Finset V)) (t := W) (by rw [card_singleton]; omega)
    have hw' := DegreeFourLive.mem_newLeaves.mp hw
    have hyw : w ≠ y := by simpa using hwy
    have hC : (covered G C).card + 3 = Fintype.card V := by
      have he := (h.invariants hs hc).2.2.1
      rw [ht,card_univ] at he
      omega
    have hs' : 4 ≤ (touching G C w).card + (fresh G C w).card := by
      rw [Nat.add_comm,touching_partition]
      exact hd w
    have hf : (fresh G C w).card ≤ 3 := by
      have he := card_le_card (show fresh G C w ⊆ univ \ covered G C from
        fun _ hv => mem_sdiff.mpr ⟨mem_univ _, ((mem_fresh G).mp hv).2⟩)
      rw [card_sdiff_of_subset (subset_univ _),card_univ] at he
      omega
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (touching G C w).card by omega)
    obtain ⟨hzd,hzp⟩ := live_O4_kill G h hs hsmall (mem_inter.mp hz).2 hw'.1 hw'.2.1 hyw
      ((G.mem_neighborFinset ..).mp (mem_inter.mp hz).1).symm
    have hzW : z ∉ W := fun hz' => (DegreeFourLive.mem_newLeaves.mp hz').2.1 (mem_inter.mp hz).2
    have hu := live_dead_gain G h hs hc Subset.rfl (insert_subset hzd hdead)
      (Finset.disjoint_left.mpr fun v hv hv' =>
        (mem_insert.mp hv').elim (fun e => hzp (e ▸ hv)) (fun hv' => Finset.disjoint_left.mp hdis hv hv'))
    rw [card_insert_of_notMem hzW] at hu
    omega

/-- O5, a newly covered leaf becomes dead. -/
theorem degreeFour_O5 {C D : Finset V} {x b y z : V}
    (h : DegreeFourLive G C x D) (hs : DegreeFourStart G C x b y)
    (hc : (G.induce (C : Set V)).Connected)
    (hsmall : ∀ v ∈ covered G C, (fresh G C v).card ≤ 1) (hd : ∀ v, 4 ≤ G.degree v)
    (hsteps : C.card + 2 ≤ D.card)
    (hz : z ∈ DegreeFourLive.newLeaves G C D) (hf : fresh G D z = ∅) :
    DegreeFourProgress G C D := by
  have hz' := DegreeFourLive.mem_newLeaves.mp hz
  have hdead := (mem_dead G).mpr ⟨hz'.1, hz'.2.2, hf⟩
  have hinv := h.invariants hs hc
  have he := live_credit G h hs hc
  have hgain := live_dead_gain G h hs hc Subset.rfl (singleton_subset_iff.mpr hdead)
    ((live_new_disjoint G hs).mono_right (singleton_subset_iff.mpr hz))
  rw [card_singleton] at hgain
  exact ⟨hinv.1, hinv.2.1, by omega, live_terminal G h hs hc hsmall hd hsteps⟩

/-- O4, a newly covered vertex other than the initial one makes an
additional old leaf dead. -/
theorem degreeFour_O4 {C D : Finset V} {x b y z w : V}
    (h : DegreeFourLive G C x D) (hs : DegreeFourStart G C x b y)
    (hc : (G.induce (C : Set V)).Connected)
    (hsmall : ∀ v ∈ covered G C, (fresh G C v).card ≤ 1) (hd : ∀ v, 4 ≤ G.degree v)
    (hsteps : C.card + 2 ≤ D.card)
    (hz : z ∈ covered G C) (hw : w ∈ covered G D)
    (hwC : w ∉ covered G C) (hwy : w ≠ y) (ha : G.Adj z w) :
    DegreeFourProgress G C D := by
  obtain ⟨hzd,hzp⟩ := live_O4_kill G h hs hsmall hz hw hwC hwy ha
  have hinv := h.invariants hs hc
  have he := live_credit G h hs hc
  have hgain := live_dead_gain G h hs hc Subset.rfl (singleton_subset_iff.mpr hzd)
    (Finset.disjoint_left.mpr fun v hv hv' => hzp (mem_singleton.mp hv' ▸ hv))
  rw [card_singleton] at hgain
  exact ⟨hinv.1, hinv.2.1, by omega, live_terminal G h hs hc hsmall hd hsteps⟩

/-- O6, after a live sequence expand a vertex with at least three fresh neighbors. -/
theorem degreeFour_O6 {C D : Finset V} {x b y z : V}
    (h : DegreeFourLive G C x D) (hs : DegreeFourStart G C x b y)
    (hc : (G.induce (C : Set V)).Connected)
    (hz : z ∈ covered G D) (hf : 3 ≤ (fresh G D z).card) :
    DegreeFourProgress G C (insert z D) := by
  have hp : 0 < (fresh G D z).card := by omega
  have hinv := h.invariants hs hc
  have he := live_credit G h hs hc
  have hd := card_le_card hinv.2.2.2
  rw [DegreeFourLive.protected_card hs] at hd
  have hcard := grow_card G hp
  have he' := credit_expand G hz hp
  have hd' := card_le_card (dead_subset_expand G hp)
  refine ⟨connected_expand G hinv.1 hz, by have := hinv.2.1; omega, by omega, ?_⟩
  intro ht
  have := terminal_new_dead G hp ht
  omega

/-- O7, a single expansion kills the other leaves whose only fresh neighbor
is the newly added vertex. The terminal credit statement records explicitly
how many new leaves the live sequence produced. -/
theorem degreeFour_O7 {C D F : Finset V} {x b y z v : V}
    (h : DegreeFourLive G C x D) (hs : DegreeFourStart G C x b y)
    (hc : (G.induce (C : Set V)).Connected)
    (hF : F ⊆ DegreeFourLive.newLeaves G C D) (hz : z ∈ F)
    (hcard : 4 ≤ F.card) (hf : ∀ w ∈ F, fresh G D w = {v}) :
    (G.induce ((insert z D : Finset V) : Set V)).Connected ∧ C.card < (insert z D).card ∧
    degreeFourCredit G C ≤ degreeFourCredit G (insert z D) ∧
    (covered G (insert z D) = univ →
      degreeFourCredit G C + ((DegreeFourLive.newLeaves G C D).card : ℤ) - 3 ≤
        degreeFourCredit G (insert z D)) := by
  have hz' := DegreeFourLive.mem_newLeaves.mp (hF hz)
  have hp : 0 < (fresh G D z).card := by simp [hf z hz]
  have hinv := h.invariants hs hc
  have he := live_credit G h hs hc
  have he' := credit_expand G hz'.1 hp
  rw [hf z hz, card_singleton, Nat.cast_one] at he'
  have hk : F.erase z ⊆ dead G (insert z D) := by
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    exact killed_by_singleton G hz'.1 (hf z hz) w
      (DegreeFourLive.mem_newLeaves.mp (hF hw)).1 hne (hf w hw)
  have hgain := live_dead_gain G h hs hc (dead_subset_expand G hp) hk
    ((live_new_disjoint G hs).mono_right ((erase_subset ..).trans hF))
  rw [card_erase_of_mem hz] at hgain
  refine ⟨connected_expand G hinv.1 hz'.1, ?_, by omega, ?_⟩
  · have hg := grow_card G hp
    have := hinv.2.1
    omega
  · intro ht
    let W := DegreeFourLive.newLeaves G C D
    have hv : v ∈ dead G (insert z D) := fresh_dead_of_terminal G ht (by simp [hf z hz])
    have hvD : v ∉ covered G D := ((mem_fresh G).mp (by simp [hf z hz] : v ∈ fresh G D z)).2
    have hvC : v ∉ covered G C := fun hv => hvD (covered_mono G ((subset_insert x C).trans h.subset) hv)
    have hdW : W.erase z ⊆ dead G (insert z D) := by
      intro w hw
      obtain ⟨hwz, hw⟩ := mem_erase.mp hw
      apply (terminal_dead G ht).mpr
      simp only [mem_insert, not_or]
      exact ⟨hwz, (DegreeFourLive.mem_newLeaves.mp hw).2.2⟩
    have hdis : Disjoint (insert b (dead G C)) (insert v (W.erase z)) := by
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      rcases mem_insert.mp hw' with rfl | hw'
      · rcases mem_insert.mp hw with rfl | hw
        · exact hvC hs.other_mem
        · exact hvC ((mem_dead G).mp hw).1
      · exact Finset.disjoint_left.mp (live_new_disjoint G hs) hw (erase_subset _ _ hw')
    have hvW : v ∉ W.erase z := fun hw =>
      hvD (DegreeFourLive.mem_newLeaves.mp (erase_subset _ _ hw)).1
    have hg := live_dead_gain G h hs hc (dead_subset_expand G hp)
      (insert_subset hv hdW) hdis
    rw [card_insert_of_notMem hvW, card_erase_of_mem (hF hz)] at hg
    have hW := card_le_card hF
    omega

private theorem live_start {C : Finset V}
    (hsmall : ∀ z ∈ covered G C, (fresh G C z).card ≤ 1)
    {x y : V} (hx : x ∈ covered G C) (ha : G.Adj x y)
    (hy : y ∉ covered G C) (hd : 4 ≤ G.degree y)
    (hO2 : (touching G C y).card ≤ 2) (hO3 : (fresh G C y).card ≤ 2) :
    ∃ b, DegreeFourStart G C x b y ∧ (fresh G (insert x C) y).card = 2 := by
  have ht := touching_partition G C y
  have hf := fresh_singleton G ha hy (hsmall x hx)
  have hxT : x ∈ touching G C y := mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ha.symm,hx⟩
  have hn : 1 < (touching G C y).card := by omega
  obtain ⟨b,hb,hbx⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x}) (t := touching G C y) (by simpa using hn)
  have hb' := mem_inter.mp hb
  have hby := ((G.mem_neighborFinset ..).mp hb'.1).symm
  refine ⟨b, ⟨by simpa using hbx, hx, hb'.2, hf, fresh_singleton G hby hy (hsmall b hb'.2)⟩, ?_⟩
  rw [fresh_after_singleton G hx hf, erase_eq_of_notMem]
  · omega
  · exact fun h => G.notMem_neighborFinset_self _ (mem_sdiff.mp h).1

/-- Every nonterminal core either has an elementary operation or admits the
initial two expansions of a live principal sequence. -/
theorem degreeFour_start_or_progress (hc : G.Connected) {C : Finset V}
    (hC : (G.induce (C : Set V)).Connected) (ht : covered G C ≠ univ)
    (hd : ∀ v, 4 ≤ G.degree v) :
    (∃ D, DegreeFourProgress G C D) ∨
      ((∀ z ∈ covered G C, (fresh G C z).card ≤ 1) ∧
        ∃ x b y, DegreeFourStart G C x b y ∧ (fresh G (insert x C) y).card = 2) := by
  by_cases h : ∃ z ∈ covered G C, 2 ≤ (fresh G C z).card
  · obtain ⟨z,hz,hf⟩ := h
    exact .inl ⟨_, degreeFour_O1 G hC hz hf⟩
  have hsmall (z : V) (hz : z ∈ covered G C) : (fresh G C z).card ≤ 1 := by
    by_contra! hh
    exact h ⟨z,hz,hh⟩
  obtain ⟨r⟩ := hC.nonempty
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card
    (card_lt_card (ssubset_of_subset_of_ne (subset_univ _) ht))
  obtain ⟨p⟩ := hc r.val w
  obtain ⟨e, -, hx, hy⟩ :=
    p.exists_boundary_dart (covered G C : Set V) (sub_covered G C r.property) hw
  have hs := fresh_singleton G e.adj hy (hsmall e.fst hx)
  have hxT : e.fst ∈ touching G C e.snd :=
    mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr e.adj.symm,hx⟩
  by_cases hT : 3 ≤ (touching G C e.snd).card
  · exact .inl ⟨_, degreeFour_O2 G hC hxT hy hT hsmall (hd _)⟩
  by_cases hF : 3 ≤ (fresh G C e.snd).card
  · exact .inl ⟨_, degreeFour_O3 G hC hx hs hF⟩
  obtain ⟨b, hb, hf⟩ := live_start G hsmall hx e.adj hy (hd _) (by omega) (by omega)
  exact .inr ⟨hsmall, e.fst, b, e.snd, hb, hf⟩

/-! ### Maximal linear sequences -/

/-- A live sequence that expands one of the two vertices born at the previous
step. At step `i`, `y i` adds `y (i+1)` and the side leaf `z i`. -/
structure Linear (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (x a : V) (r : ℕ) where
  S : ℕ → Finset V
  y : ℕ → V
  z : ℕ → V
  S0 : S 0 = insert x C
  y0 : y 0 = a
  step (i : ℕ) (hi : i < r) : S (i+1) = insert (y i) (S i)
  birth (i : ℕ) (hi : i < r) : fresh G (S i) (y i) = {y (i+1), z i}
  separate (i : ℕ) (hi : i < r) : y (i+1) ≠ z i

namespace Linear
variable {G} {C : Finset V} {x b a : V} {r : ℕ} (P : Linear G C x a r)

private theorem y_mem (hs : DegreeFourStart G C x b a) {i : ℕ} (hi : i ≤ r) :
    P.y i ∈ covered G (P.S i) := by
  induction i with
  | zero => rw [P.S0,P.y0,singleton_expansion G hs.expand_mem hs.expand_fresh]; exact mem_insert_self ..
  | succ i ih =>
    have h := Nat.lt_of_succ_le hi
    rw [P.step i h, covered_expand G (ih (by omega)), P.birth i h]
    exact mem_union_right _ (mem_insert_self ..)

private theorem birth_mem {i : ℕ} (hi : i < r) :
    P.y (i+1) ∈ fresh G (P.S i) (P.y i) ∧ P.z i ∈ fresh G (P.S i) (P.y i) := by
  rw [P.birth i hi]
  simp

private theorem sub {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : P.S i ⊆ P.S j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Subset.rfl
  | succ j ih =>
    obtain h | h := Nat.eq_or_lt_of_le hij
    · subst i; exact Subset.rfl
    · rw [P.step j (by omega)]
      exact (ih (by omega) (by omega)).trans (subset_insert ..)

private theorem old_sub {i : ℕ} (hi : i ≤ r) : C ⊆ P.S i :=
  (show C ⊆ P.S 0 by rw [P.S0]; exact subset_insert ..).trans (P.sub (Nat.zero_le _) hi)

private theorem y_out (hs : DegreeFourStart G C x b a) {i : ℕ} (hi : i ≤ r) :
    P.y i ∉ covered G C := by
  cases i with
  | zero => rw [P.y0]; exact ((mem_fresh G).mp (by simp [hs.expand_fresh] : a ∈ fresh G C x)).2
  | succ i =>
    exact fun hm => ((mem_fresh G).mp (P.birth_mem (by omega : i < r)).1).2
      (covered_mono G (P.old_sub (by omega)) hm)

private theorem live (hs : DegreeFourStart G C x b a) {i : ℕ} (hi : i ≤ r) :
    DegreeFourLive G C x (P.S i) := by
  induction i with
  | zero => rw [P.S0]; exact .start
  | succ i ih =>
    have h : i < r := Nat.lt_of_succ_le hi
    rw [P.step i h]
    exact .step (ih (by omega)) (P.y_mem hs (by omega)) (P.y_out hs (by omega))
      (by simp [P.birth i h, P.separate i h])

private theorem card_core (hs : DegreeFourStart G C x b a) {i : ℕ} (hi : i ≤ r) :
    (P.S i).card = C.card + 1 + i := by
  induction i with
  | zero =>
    have hp : 0 < (fresh G C x).card := by simp [hs.expand_fresh]
    rw [P.S0,grow_card G hp,Nat.add_zero]
  | succ i ih =>
    have h : i < r := Nat.lt_of_succ_le hi
    have hp : 0 < (fresh G (P.S i) (P.y i)).card := by simp [P.birth i h]
    rw [P.step i h,grow_card G hp,ih (by omega),Nat.add_assoc]

private theorem z_mem (hs : DegreeFourStart G C x b a) {i j : ℕ} (hij : i < j)
    (hj : j ≤ r) : P.z i ∈ covered G (P.S j) := by
  have h : i < r := by omega
  apply covered_mono G (P.sub (show i+1 ≤ j by omega) hj)
  rw [P.step i h, covered_expand G (P.y_mem hs (by omega))]
  exact mem_union_right _ (P.birth_mem h).2

private theorem covered_iff (hs : DegreeFourStart G C x b a) {i : ℕ} (hi : i ≤ r)
    {v : V} :
    v ∈ covered G (P.S i) ↔ v ∈ covered G C ∨
      (∃ j ≤ i, v = P.y j) ∨ (∃ j < i, v = P.z j) := by
  induction i with
  | zero =>
    rw [P.S0,singleton_expansion G hs.expand_mem hs.expand_fresh,mem_insert]
    simp only [Nat.le_zero, exists_eq_left, P.y0, Nat.not_lt_zero, false_and,
      exists_false, or_false]
    exact or_comm
  | succ i ih =>
    have h : i < r := Nat.lt_of_succ_le hi
    rw [P.step i h, covered_expand G (P.y_mem hs (by omega)), P.birth i h,mem_union,
      ih (by omega),mem_insert,mem_singleton]
    constructor
    · rintro ((ho | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) | (rfl | rfl))
      · exact .inl ho
      · exact .inr (.inl ⟨j,by omega,rfl⟩)
      · exact .inr (.inr ⟨j,by omega,rfl⟩)
      · exact .inr (.inl ⟨i+1,by omega,rfl⟩)
      · exact .inr (.inr ⟨i,by omega,rfl⟩)
    · rintro (ho | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
      · exact .inl (.inl ho)
      · obtain h | h := Nat.eq_or_lt_of_le hj
        · subst j; exact .inr (.inl rfl)
        · exact .inl (.inr (.inl ⟨j,by omega,rfl⟩))
      · obtain h | h := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)
        · subst j; exact .inr (.inr rfl)
        · exact .inl (.inr (.inr ⟨j,h,rfl⟩))

private theorem core_iff {i : ℕ} (hi : i ≤ r) {v : V} :
    v ∈ P.S i ↔ v ∈ insert x C ∨ ∃ j < i, v = P.y j := by
  induction i with
  | zero => rw [P.S0]; simp
  | succ i ih =>
    rw [P.step i (by omega),mem_insert,ih (by omega)]
    constructor
    · rintro (rfl | h | ⟨j,hj,rfl⟩)
      · exact .inr ⟨i,by omega,rfl⟩
      · exact .inl h
      · exact .inr ⟨j,by omega,rfl⟩
    · rintro (h | ⟨j,hj,rfl⟩)
      · exact .inr (.inl h)
      · obtain h | h := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)
        · subst j; exact .inl rfl
        · exact .inr (.inr ⟨j,h,rfl⟩)

private theorem y_ne_y (hs : DegreeFourStart G C x b a)
    {i j : ℕ} (hi : i < j) (hj : j ≤ r) : P.y i ≠ P.y j := by
  have h : j - 1 < r := by omega
  have he : j - 1 + 1 = j := by omega
  have hf := (P.birth_mem h).1
  rw [he] at hf
  exact fun e => ((mem_fresh G).mp hf).2
    (e ▸ covered_mono G (P.sub (by omega) (by omega)) (P.y_mem hs (by omega) : P.y i ∈ _))

private theorem z_ne_z (hs : DegreeFourStart G C x b a)
    {i j : ℕ} (hi : i < j) (hj : j < r) : P.z i ≠ P.z j :=
  fun e => ((mem_fresh G).mp (P.birth_mem hj).2).2 (e ▸ P.z_mem hs hi (by omega))

private theorem y_ne_z (hs : DegreeFourStart G C x b a)
    {i j : ℕ} (hi : i ≤ r) (hj : j < r) : P.y i ≠ P.z j := by
  rcases lt_trichotomy i (j+1) with h | h | h
  · exact fun e => ((mem_fresh G).mp (P.birth_mem hj).2).2
      (e ▸ covered_mono G (P.sub (by omega) (by omega)) (P.y_mem hs hi))
  · subst i
    exact P.separate j hj
  · have hn : i - 1 < r := by omega
    have he : i - 1 + 1 = i := by omega
    have hf := (P.birth_mem hn).1
    rw [he] at hf
    exact fun e => ((mem_fresh G).mp hf).2 (e.symm ▸ P.z_mem hs (by omega) (by omega))

private theorem z_out {i : ℕ} (hi : i < r) : P.z i ∉ covered G C :=
  fun h => ((mem_fresh G).mp (P.birth_mem hi).2).2
    (covered_mono G (P.old_sub (by omega)) h)

private theorem y_leaf (hs : DegreeFourStart G C x b a) {i : ℕ} (hi : i ≤ r) :
    P.y i ∈ DegreeFourLive.newLeaves G C (P.S i) := by
  refine DegreeFourLive.mem_newLeaves.mpr ⟨P.y_mem hs hi, P.y_out hs hi, ?_⟩
  intro hf
  rcases (P.core_iff hi).mp hf with h | ⟨j,hj,he⟩
  · exact P.y_out hs hi (insert_subset hs.expand_mem (sub_covered G C) h)
  · exact P.y_ne_y hs hj hi he.symm

private theorem z_leaf (hs : DegreeFourStart G C x b a) {i j : ℕ} (hi : i < j) (hj : j ≤ r) :
    P.z i ∈ DegreeFourLive.newLeaves G C (P.S j) := by
  refine DegreeFourLive.mem_newLeaves.mpr ⟨P.z_mem hs hi hj, P.z_out (by omega), ?_⟩
  intro hf
  rcases (P.core_iff hj).mp hf with h | ⟨k,hk,he⟩
  · exact P.z_out (by omega) (insert_subset hs.expand_mem (sub_covered G C) h)
  · exact P.y_ne_z hs (by omega) (by omega) he.symm

private theorem adj_y_prev {i j : ℕ} (hi : i < j)
    (hj : j ≤ r) (ha : G.Adj (P.y i) (P.y j)) : i + 1 = j := by
  by_contra h
  have hf := (P.birth_mem (show j-1 < r by omega)).1
  rw [show j-1+1=j by omega] at hf
  have hm : P.y i ∈ P.S (j-1) := by
    apply (P.core_iff (by omega)).mpr
    exact .inr ⟨i, by omega, rfl⟩
  exact ((mem_fresh G).mp hf).2 ((mem_covered G).mpr (.inr ⟨_,hm,ha⟩))

private theorem adj_z_prev {i j : ℕ} (hi : i < r) (hj : j ≤ i)
    (ha : G.Adj (P.y j) (P.z i)) : j = i := by
  by_contra h
  have hm : P.y j ∈ P.S i := by
    apply (P.core_iff hi.le).mpr
    exact .inr ⟨j, by omega, rfl⟩
  exact ((mem_fresh G).mp (P.birth_mem hi).2).2
    ((mem_covered G).mpr (.inr ⟨_,hm,ha⟩))

private def append {u v : V} (h : fresh G (P.S r) (P.y r) = {u,v}) (huv : u ≠ v) :
    Linear G C x a (r+1) := by
  refine ⟨Function.update P.S (r+1) (insert (P.y r) (P.S r)),
    Function.update P.y (r+1) u, Function.update P.z r v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega),P.S0]
  · rw [Function.update_of_ne (by omega),P.y0]
  all_goals
    intro i hi
    by_cases he : i = r
    · subst i
      simp_all
    · have hi' : i < r := by omega
      simp only [Function.update_of_ne (show i ≠ r+1 by omega),
        Function.update_of_ne (show i+1 ≠ r+1 by omega), Function.update_of_ne he]
      first | exact P.step i hi' | exact P.birth i hi' | exact P.separate i hi'

private theorem extend {u v : V} (h : fresh G (P.S r) (P.y r) = {u,v}) (huv : u ≠ v) :
    Nonempty (Linear G C x a (r+1)) := ⟨P.append h huv⟩

include P in
private def flipLast (hr : 0 < r) : Linear G C x a r := by
  refine ⟨P.S, Function.update P.y r (P.z (r-1)),
    Function.update P.z (r-1) (P.y r), P.S0, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega),P.y0]
  · intro i hi
    simpa only [Function.update_of_ne (show i ≠ r by omega)] using P.step i hi
  · intro i hi
    simp only [Function.update_of_ne (show i ≠ r by omega)]
    by_cases he : i = r-1
    · have h : i+1 = r := by omega
      rw [show r-1=i by omega, h, Function.update_self, Function.update_self,
        ← pair_comm]
      simpa only [h] using P.birth i hi
    · rw [Function.update_of_ne (show i+1 ≠ r by omega),Function.update_of_ne he,P.birth i hi]
  · intro i hi
    by_cases he : i = r-1
    · have h : i+1 = r := by omega
      rw [show r-1=i by omega, h, Function.update_self, Function.update_self]
      exact fun e => P.separate i hi (by simpa only [h] using e.symm)
    · simpa only [Function.update_of_ne (show i+1 ≠ r by omega),Function.update_of_ne he]
        using P.separate i hi

end Linear

private theorem exists_longest_linear {C : Finset V} {x b a : V}
    (hs : DegreeFourStart G C x b a) (hf : (fresh G (insert x C) a).card = 2) :
    ∃ r, 0 < r ∧ Nonempty (Linear G C x a r) ∧
      ∀ s, Nonempty (Linear G C x a s) → s ≤ r := by
  classical
  obtain ⟨u,v,huv,hu⟩ := card_eq_two.mp hf
  have h1 : Nonempty (Linear G C x a 1) := by
    refine ⟨⟨fun i => if i = 0 then insert x C else insert a (insert x C),
      fun i => if i = 0 then a else u, fun _ => v, by simp, by simp, ?_, ?_, ?_⟩⟩
    all_goals
      intro i hi
      have : i = 0 := by omega
      subst i
      simp [hu,huv]
  have hbnd {n : ℕ} (h : Nonempty (Linear G C x a n)) : n ≤ Fintype.card V := by
    obtain ⟨P⟩ := h
    have hl := card_le_univ (P.S n)
    rw [P.card_core hs le_rfl] at hl
    omega
  let M := Fintype.card V
  let Q (r : ℕ) := Nonempty (Linear G C x a r)
  let r := Nat.findGreatest Q M
  have hr := Nat.le_findGreatest (P := Q) (hbnd h1) h1
  change 1 ≤ r at hr
  exact ⟨r, hr, Nat.findGreatest_spec (P := Q) (hbnd h1) h1,
    fun s h => Nat.le_findGreatest (P := Q) (hbnd h) h⟩

structure NoProgress (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (x b a : V) : Prop where
  initial : DegreeFourStart G C x b a
  connected : (G.induce (C : Set V)).Connected
  small : ∀ z ∈ covered G C, (fresh G C z).card ≤ 1
  degree : ∀ z, 4 ≤ G.degree z
  none : ∀ D, ¬DegreeFourProgress G C D

namespace NoProgress
variable {G} {C : Finset V} {x b a : V} (H : NoProgress G C x b a)

include H in
private theorem fresh_le_two {D : Finset V} {z : V} (h : DegreeFourLive G C x D)
    (hz : z ∈ covered G D) : (fresh G D z).card ≤ 2 := by
  by_contra! hf
  exact H.none _ (degreeFour_O6 G h H.initial H.connected hz hf)

include H in
private theorem fresh_pos {D : Finset V} {z : V} (h : DegreeFourLive G C x D)
    (hD : C.card + 2 ≤ D.card) (hz : z ∈ DegreeFourLive.newLeaves G C D) :
    0 < (fresh G D z).card := by
  by_contra! hf
  exact H.none _ (degreeFour_O5 G h H.initial H.connected H.small H.degree hD hz
    (card_eq_zero.mp (by omega)))

include H in
private theorem no_old_adj {D : Finset V} {z w : V} (h : DegreeFourLive G C x D)
    (hD : C.card + 2 ≤ D.card) (hz : z ∈ covered G C)
    (hw : w ∈ covered G D) (hwC : w ∉ covered G C) (hwa : w ≠ a) : ¬G.Adj z w :=
  fun ha => H.none _ (degreeFour_O4 G h H.initial H.connected H.small H.degree hD hz hw hwC hwa ha)

end NoProgress

private theorem fresh_pair_of_adj {C : Finset V} {w u v : V}
    (h : (fresh G C w).card ≤ 2) (hu : u ∈ fresh G C w) (hv : v ∈ fresh G C w)
    (hne : u ≠ v) : fresh G C w = {u,v} :=
  (eq_of_subset_of_card_le (by simp [insert_subset, hu, hv]) (by simpa [hne] using h)).symm

private theorem fresh_pair_expand {C : Finset V} {x u v : V} (hx : x ∈ covered G C)
    (hf : fresh G C x = {u,v}) :
    covered G (insert x C) = insert u (insert v (covered G C)) := by
  rw [covered_expand G hx,hf]
  ext z
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

namespace Linear
variable {G} {C : Finset V} {x b a : V} {r : ℕ} (P : Linear G C x a r)

private theorem last_fresh_singleton (H : NoProgress G C x b a) (hr : 0 < r)
    (hmax : ∀ s, Nonempty (Linear G C x a s) → s ≤ r) :
    ∃ v, fresh G (P.S r) (P.y r) = {v} := by
  have hi := P.live H.initial (le_refl r)
  have hcard := P.card_core H.initial (le_refl r)
  have hf := H.fresh_le_two hi (P.y_mem H.initial (le_refl r))
  have hp := H.fresh_pos hi (by omega) (P.y_leaf H.initial (le_refl r))
  have h1 : (fresh G (P.S r) (P.y r)).card = 1 := by
    by_contra h
    obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (show (fresh G (P.S r) (P.y r)).card = 2 by omega)
    have := hmax _ (P.extend he huv)
    omega
  exact card_eq_one.mp h1

/-- The last continuation has two side-leaf neighbors. -/
private theorem last_adj_side (H : NoProgress G C x b a) (hr : 0 < r) {v : V}
    (hf : fresh G (P.S r) (P.y r) = {v}) :
    ∃ t < r, ∃ s < r, t < s ∧ G.Adj (P.y r) (P.z t) ∧ G.Adj (P.y r) (P.z s) := by
  classical
  let R := (range r).filter fun i => G.Adj (P.y r) (P.z i)
  have hsub : G.neighborFinset (P.y r) ⊆ insert v (insert (P.y (r-1)) (R.image P.z)) := by
    intro u hu
    have ha := (G.mem_neighborFinset ..).mp hu
    by_cases hc : u ∈ covered G (P.S r)
    · rcases (P.covered_iff H.initial le_rfl).mp hc with ho | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · have hn : P.y r ≠ a := fun e =>
          P.y_ne_y H.initial hr le_rfl (P.y0.trans e.symm)
        have hD := P.card_core H.initial (le_refl r)
        exact (H.no_old_adj (P.live H.initial le_rfl) (by omega) ho
          (P.y_mem H.initial le_rfl) (P.y_out H.initial le_rfl) hn ha.symm).elim
      · obtain h | h := Nat.eq_or_lt_of_le hi
        · exact (ha.ne (congrArg P.y h.symm)).elim
        · have he := P.adj_y_prev h le_rfl ha.symm
          have hi : i = r-1 := by omega
          exact mem_insert_of_mem (mem_insert.mpr (.inl (congrArg P.y hi)))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi,ha⟩,rfl⟩))
    · exact mem_insert.mpr (.inl (mem_singleton.mp (hf ▸ (mem_fresh G).mpr ⟨ha,hc⟩)))
  have hcard := card_le_card hsub
  rw [G.card_neighborFinset_eq_degree] at hcard
  have hsum := (card_insert_le v (insert (P.y (r-1)) (R.image P.z))).trans
    (Nat.add_le_add_right (card_insert_le (P.y (r-1)) (R.image P.z)) 1)
  have hR : 2 ≤ R.card := by
    have := card_image_le (s := R) (f := P.z)
    have := H.degree (P.y r)
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨j,hj,hji⟩ := exists_mem_notMem_of_card_lt_card
    (s := {i}) (t := R) (by rw [card_singleton]; omega)
  obtain ⟨hi',hai⟩ := mem_filter.mp hi
  obtain ⟨hj',haj⟩ := mem_filter.mp hj
  have hji' : j ≠ i := by simpa using hji
  rcases lt_or_gt_of_ne hji' with h | h
  · exact ⟨j,mem_range.mp hj',i,mem_range.mp hi',h,haj,hai⟩
  · exact ⟨i,mem_range.mp hi',j,mem_range.mp hj',h,hai,haj⟩

end Linear

namespace Linear
variable {G} {C : Finset V} {x b a : V} {r : ℕ} (P : Linear G C x a r)

private def truncate {s : ℕ} (hs : s ≤ r) : Linear G C x a s where
  S := P.S
  y := P.y
  z := P.z
  S0 := P.S0
  y0 := P.y0
  step i hi := P.step i (hi.trans_le hs)
  birth i hi := P.birth i (hi.trans_le hs)
  separate i hi := P.separate i (hi.trans_le hs)

private theorem y_uncovered {i j : ℕ} (hi : i < j) (hj : j ≤ r) :
    P.y j ∉ covered G (P.S i) := by
  have hf := (P.birth_mem (show j-1 < r by omega)).1
  rw [show j-1+1=j by omega] at hf
  exact fun h => ((mem_fresh G).mp hf).2 (covered_mono G (P.sub (by omega) (by omega)) h)

private theorem z_uncovered {i j : ℕ} (hi : i ≤ j) (hj : j < r) :
    P.z j ∉ covered G (P.S i) :=
  fun h => ((mem_fresh G).mp (P.birth_mem hj).2).2
    (covered_mono G (P.sub hi hj.le) h)

private theorem fresh_after_side {t i : ℕ} (ht : t < i) (hi : i < r) {v : V}
    (H : NoProgress G C x b a) (ha : G.Adj (P.z t) (P.y r)) (hv : v ∈ fresh G (P.S r) (P.z t)) :
    fresh G (P.S i) (P.z t) = {P.y r,v} := by
  have hv' := (mem_fresh G).mp hv
  have hw := P.y_uncovered hi le_rfl
  have hv'' := fresh_subset_of_subset G (P.sub hi.le le_rfl) _ hv
  exact fresh_pair_of_adj G
    (H.fresh_le_two (P.live H.initial hi.le) (P.z_mem H.initial ht hi.le))
    ((mem_fresh G).mpr ⟨ha, hw⟩) hv'' (fun e => hv'.2 (e ▸ P.y_mem H.initial le_rfl))

private theorem align_side (H : NoProgress G C x b a)
    (hmax : ∀ s, Nonempty (Linear G C x a s) → s ≤ r)
    {t s : ℕ} (ht : t < s) (hs : s < r)
    (hat : G.Adj (P.y r) (P.z t)) (has : G.Adj (P.y r) (P.z s))
    {v : V} (hv : fresh G (P.S r) (P.y r) = {v}) :
    v ∈ fresh G (P.S r) (P.z t) := by
  have hcard := P.card_core H.initial (le_refl r)
  obtain ⟨u,hu⟩ := card_pos.mp (H.fresh_pos (P.live H.initial le_rfl)
    (by omega) (P.z_leaf H.initial (by omega) le_rfl : P.z t ∈ _))
  by_contra h
  have huv : u ≠ v := fun e => h (e ▸ hu)
  let E := insert (P.z t) (P.S (t+1))
  have hzt := P.z_mem H.initial (show t < t+1 by omega) (show t+1 ≤ r by omega)
  have hpair := P.fresh_after_side (show t < t+1 by omega) (show t+1 < r by omega) H hat.symm hu
  have he : covered G E = insert (P.y r) (insert u (covered G (P.S (t+1)))) :=
    fresh_pair_expand G hzt hpair
  have hE : DegreeFourLive G C x E :=
    .step (P.live H.initial (show t+1 ≤ r by omega)) hzt (P.z_out (by omega))
      (by rw [hpair]; simp [show P.y r ≠ u from fun e => ((mem_fresh G).mp hu).2 (e ▸ P.y_mem H.initial le_rfl)])
  have hw : P.y r ∈ covered G E := he.symm ▸ mem_insert_self ..
  have hv' : v ∈ fresh G (P.S r) (P.y r) := hv.symm ▸ mem_singleton_self v
  have hvE : v ∈ fresh G E (P.y r) := by
    rw [mem_fresh,he]
    simp only [mem_insert,not_or]
    exact ⟨((mem_fresh G).mp hv').1, ((mem_fresh G).mp hv').1.ne.symm, huv.symm,
      ((mem_fresh G).mp hv').2 ∘ fun h => covered_mono G (P.sub (by omega) le_rfl) h⟩
  have hzE : P.z s ∈ fresh G E (P.y r) := by
    rw [mem_fresh,he]
    simp only [mem_insert,not_or]
    exact ⟨has, (P.y_ne_z H.initial le_rfl hs).symm,
      fun e => ((mem_fresh G).mp hu).2 (e ▸ P.z_mem H.initial hs le_rfl),
      P.z_uncovered (by omega) hs⟩
  have hvz : v ≠ P.z s := fun e => ((mem_fresh G).mp hv').2 (e.symm ▸ P.z_mem H.initial hs le_rfl)
  have he' := fresh_pair_of_adj G (H.fresh_le_two hE hw) hvE hzE hvz
  by_cases hlast : t+1 = r-1
  · let Q := (P.truncate (s := t+1) (by omega)).flipLast (by omega)
    have hQ : Q.S (t+1) = P.S (t+1) := rfl
    have hQ' : Q.y (t+1) = P.z t := by simp [Q,flipLast,truncate]
    have hne : P.y r ≠ u := fun e => ((mem_fresh G).mp hu).2 (e ▸ P.y_mem H.initial le_rfl)
    let R' := Q.append (u := P.y r) (v := u) (by rw [hQ,hQ',hpair]) hne
    have hR : R'.S (t+1+1) = E := by simp [R',append,hQ,hQ',E]
    have hR' : R'.y (t+1+1) = P.y r := by simp [R',append]
    have hlong := hmax _ (R'.extend (u := v) (v := P.z s) (by rw [hR,hR',he']) hvz)
    omega
  · have hk : r-1 < r := by omega
    have ha := ((mem_fresh G).mp (P.birth_mem hk).1).1
    rw [show r-1+1=r by omega] at ha
    have hm : P.y (r-1) ∈ fresh G E (P.y r) := by
      rw [mem_fresh,he]
      simp only [mem_insert,not_or]
      exact ⟨ha.symm, P.y_ne_y H.initial hk le_rfl,
        fun e => ((mem_fresh G).mp hu).2 (e ▸ covered_mono G (P.sub (by omega) le_rfl)
          (P.y_mem H.initial (show r-1 ≤ r by omega))),
        P.y_uncovered (by omega) (by omega)⟩
    rw [he',mem_insert,mem_singleton] at hm
    rcases hm with e | e
    · exact ((mem_fresh G).mp hv').2 (e ▸ covered_mono G (P.sub (by omega) le_rfl)
        (P.y_mem H.initial (show r-1 ≤ r by omega)))
    · exact P.y_ne_z H.initial (by omega) hs e

end Linear

namespace NoProgress
variable {G} {C : Finset V} {x b a : V} (H : NoProgress G C x b a)

include H in
private theorem advance {D : Finset V} {p u v : V} (h : DegreeFourLive G C x D)
    (hp : p ∈ covered G D) (hpC : p ∉ covered G C)
    (hu : u ∈ fresh G D p) (hv : v ∈ fresh G D p) (hne : u ≠ v) :
    DegreeFourLive G C x (insert p D) ∧
      covered G (insert p D) = insert u (insert v (covered G D)) := by
  have hf := fresh_pair_of_adj G (H.fresh_le_two h hp) hu hv hne
  exact ⟨.step h hp hpC (by simp [hf,hne]), fresh_pair_expand G hp hf⟩

end NoProgress

namespace Linear
variable {G} {C : Finset V} {x b a : V} {r : ℕ} (P : Linear G C x a r)

/-- If the last continuation met a second side leaf before the last step,
the sequence could be rerouted backwards to leave a dead leaf. -/
private theorem second_side_last (H : NoProgress G C x b a)
    {t s : ℕ} (ht : t < s) (hs : s < r)
    (hat : G.Adj (P.y r) (P.z t)) (has : G.Adj (P.y r) (P.z s))
    {v : V} (hv : v ∈ fresh G (P.S r) (P.y r))
    (hvt : v ∈ fresh G (P.S r) (P.z t)) : s = r-1 := by
  by_contra! h
  have hs' : s < r-1 := by omega
  have hk : r-1 < r := by omega
  have hzy := P.fresh_after_side ht hs H hat.symm hvt
  let D := insert (P.z t) (P.S s)
  have hvD' := (mem_fresh G).mp hv
  have hvD : v ∉ covered G (P.S r) := hvD'.2
  have ham : P.y r ≠ v := hvD'.1.ne
  have hzMem := P.z_mem H.initial ht hs.le
  have hcD : covered G D = insert (P.y r) (insert v (covered G (P.S s))) :=
    fresh_pair_expand G hzMem hzy
  have hD : DegreeFourLive G C x D :=
    .step (P.live H.initial hs.le) hzMem (P.z_out (by omega)) (by simp [hzy,ham])
  have hwD : P.y r ∈ covered G D := hcD.symm ▸ mem_insert_self ..
  have hyv {i : ℕ} (hi : i ≤ r) : P.y i ≠ v :=
    fun e => hvD (e ▸ covered_mono G (P.sub hi le_rfl) (P.y_mem H.initial hi))
  have hzv {i : ℕ} (hi : i < r) : P.z i ≠ v :=
    fun e => hvD (e ▸ P.z_mem H.initial hi le_rfl)
  have hrAdj := ((mem_fresh G).mp (P.birth_mem hk).1).1
  rw [show r-1+1=r by omega] at hrAdj
  have h1 : P.y (r-1) ∈ fresh G D (P.y r) := by
    simp only [mem_fresh,hcD,mem_insert,not_or]
    exact ⟨hrAdj.symm,P.y_ne_y H.initial hk le_rfl,hyv (by omega),P.y_uncovered hs' (by omega)⟩
  have h2 : P.z s ∈ fresh G D (P.y r) := by
    simp only [mem_fresh,hcD,mem_insert,not_or]
    exact ⟨has,(P.y_ne_z H.initial le_rfl hs).symm,hzv hs,P.z_uncovered le_rfl hs⟩
  obtain ⟨hE,hEq⟩ := H.advance hD hwD (P.y_out H.initial le_rfl) h1 h2
    (P.y_ne_z H.initial hk.le hs)
  let E := insert (P.y r) D
  let Base := insert (P.z s) (insert (P.y r) (insert v (covered G (P.S s))))
  let Good (j : ℕ) := ∃ K : Finset V, DegreeFourLive G C x K ∧ P.S s ⊆ K ∧ P.y s ∉ K ∧
    ∀ u, u ∈ covered G K ↔ u ∈ Base ∨
      (∃ i, j ≤ i ∧ i < r ∧ u = P.y i) ∨ (∃ i, j < i ∧ i < r ∧ u = P.z i)
  have htop : Good (r-1) := by
    refine ⟨E,hE,?_,?_,?_⟩
    · exact (subset_insert (P.z t) (P.S s)).trans (subset_insert (P.y r) D)
    · have hy0 := (DegreeFourLive.mem_newLeaves.mp (P.y_leaf H.initial hs.le)).2.2
      simp only [E,D,mem_insert,not_or]
      exact ⟨P.y_ne_y H.initial hs le_rfl,P.y_ne_z H.initial hs.le (by omega),hy0⟩
    · intro u
      have he : covered G E = insert (P.y (r-1)) Base := by rw [hEq,hcD]
      rw [he,mem_insert]
      constructor
      · rintro (rfl | h)
        · exact .inr (.inl ⟨r-1,le_rfl,hk,rfl⟩)
        · exact .inl h
      · rintro (h | ⟨i,hi,hi',rfl⟩ | ⟨i,hi,hi',_⟩)
        · exact .inr h
        · have : i = r-1 := by omega
          subst i
          exact .inl rfl
        · omega
  have hdown (j : ℕ) (hjr : j < r-1) (hjs : s+1 ≤ j) (hK : Good (j+1)) : Good j := by
    obtain ⟨K,hKl,hKs,hKnot,hKe⟩ := hK
    have hjr' : j+1 < r := by omega
    have hjMem := (hKe _).mpr (.inr (.inl ⟨j+1,le_rfl,hjr',rfl⟩))
    have hyj : P.y j ∉ covered G K := by
      intro hj
      rcases (hKe _).mp hj with hbase | ⟨i,hi,hir,he⟩ | ⟨i,hi,hir,he⟩
      · have hh : P.y j ∉ covered G (P.S s) := P.y_uncovered (by omega) (by omega)
        have hn : P.y j ∉ Base := by
          simp only [Base,mem_insert,not_or]
          exact ⟨P.y_ne_z H.initial (by omega) hs,P.y_ne_y H.initial (by omega) le_rfl,hyv (by omega),hh⟩
        exact hn hbase
      · exact P.y_ne_y H.initial (by omega : j < i) hir.le he
      · exact P.y_ne_z H.initial (by omega : j ≤ r) hir he
    have hzj : P.z (j+1) ∉ covered G K := by
      intro hj
      rcases (hKe _).mp hj with hbase | ⟨i,hi,hir,he⟩ | ⟨i,hi,hir,he⟩
      · have hh : P.z (j+1) ∉ Base := by
          simp only [Base,mem_insert,not_or]
          exact ⟨(P.z_ne_z H.initial (by omega : s < j+1) hjr').symm,
            (P.y_ne_z H.initial le_rfl hjr').symm,hzv hjr',P.z_uncovered (by omega) hjr'⟩
        exact hh hbase
      · exact P.y_ne_z H.initial hir.le hjr' he.symm
      · exact P.z_ne_z H.initial (by omega : j+1 < i) hir he
    obtain ⟨hL, hLe⟩ := H.advance hKl hjMem (P.y_out H.initial hjr'.le)
      ((mem_fresh G).mpr ⟨((mem_fresh G).mp (P.birth_mem (show j < r by omega)).1).1.symm,hyj⟩)
      ((mem_fresh G).mpr ⟨((mem_fresh G).mp (P.birth_mem hjr').2).1,hzj⟩)
      (P.y_ne_z H.initial (by omega) hjr')
    refine ⟨_,hL,hKs.trans (subset_insert ..),?_,?_⟩
    · simp only [mem_insert,not_or]
      exact ⟨P.y_ne_y H.initial (by omega) (by omega),hKnot⟩
    · intro u
      rw [hLe,mem_insert,mem_insert,hKe]
      constructor
      · rintro (rfl | rfl | hb | ⟨i,hi,hir,rfl⟩ | ⟨i,hi,hir,rfl⟩)
        · exact .inr (.inl ⟨j,le_rfl,by omega,rfl⟩)
        · exact .inr (.inr ⟨j+1,by omega,hjr',rfl⟩)
        · exact .inl hb
        · exact .inr (.inl ⟨i,by omega,hir,rfl⟩)
        · exact .inr (.inr ⟨i,by omega,hir,rfl⟩)
      · rintro (hb | ⟨i,hi,hir,rfl⟩ | ⟨i,hi,hir,rfl⟩)
        · exact .inr (.inr (.inl hb))
        · obtain he | he := Nat.eq_or_lt_of_le hi
          · exact .inl (congrArg P.y he.symm)
          · exact .inr (.inr (.inr (.inl ⟨i,by omega,hir,rfl⟩)))
        · obtain he | he := Nat.eq_or_lt_of_le (show j+1 ≤ i by omega)
          · exact .inr (.inl (congrArg P.z he.symm))
          · exact .inr (.inr (.inr (.inr ⟨i,he,hir,rfl⟩)))
  have hgood : Good (s+1) := Nat.decreasingInduction' (motive := Good) (n := r-1) hdown (by omega) htop
  obtain ⟨K,hKl,hKs,hKnot,hKe⟩ := hgood
  have hp := card_le_card hKs
  rw [P.card_core H.initial hs.le] at hp
  have hT := H.fresh_pos hKl (by omega)
    (DegreeFourLive.mem_newLeaves.mpr ⟨covered_mono G hKs (P.y_mem H.initial hs.le),
      P.y_out H.initial hs.le,hKnot⟩)
  have hsub := fresh_subset_of_subset G hKs (P.y s)
  rw [P.birth s hs] at hsub
  obtain ⟨q,hq⟩ := card_pos.mp hT
  rcases mem_insert.mp (hsub hq) with rfl | hq'
  · exact ((mem_fresh G).mp hq).2 ((hKe _).mpr (.inr (.inl ⟨_,le_rfl,by omega,rfl⟩)))
  · obtain rfl := mem_singleton.mp hq'
    exact ((mem_fresh G).mp hq).2 ((hKe _).mpr (.inl (mem_insert_self ..)))

end Linear

namespace Linear
variable {G} {C : Finset V} {x b a : V} {r : ℕ} (P : Linear G C x a r)

private theorem last_side_data (H : NoProgress G C x b a) (hr : 0 < r)
    (hmax : ∀ s, Nonempty (Linear G C x a s) → s ≤ r) :
    ∃ v t, t < r-1 ∧ fresh G (P.S r) (P.y r) = {v} ∧
      G.Adj (P.y r) (P.z t) ∧ v ∈ fresh G (P.S r) (P.z t) ∧
      G.Adj (P.y r) (P.z (r-1)) := by
  obtain ⟨v, hv⟩ := P.last_fresh_singleton H hr hmax
  obtain ⟨t,ht,s,hs,hts,hat,has⟩ := P.last_adj_side H hr hv
  have hf := P.align_side H hmax hts hs hat has hv
  have he := P.second_side_last H hts hs hat has (hv.symm ▸ mem_singleton_self v) hf
  exact ⟨v,t,by omega,hv,hat,hf,he ▸ has⟩

private theorem previous_side_fresh (H : NoProgress G C x b a)
    {t : ℕ} (ht : t < r-1) {w v : V}
    (hw : w ∉ covered G (P.S (r-1))) (hwv : w ≠ v)
    (hwt : G.Adj (P.z t) w) (hv : v ∈ fresh G (P.S r) (P.z t)) :
    fresh G (P.S (r-1)) (P.z t) = {w,v} := by
  have hsub := fresh_subset_of_subset G (P.sub (Nat.sub_le r 1) le_rfl) (P.z t)
  exact fresh_pair_of_adj G
    (H.fresh_le_two (P.live H.initial (Nat.sub_le ..))
      (P.z_mem H.initial ht (Nat.sub_le ..))) ((mem_fresh G).mpr ⟨hwt,hw⟩) (hsub hv) hwv

/-- When no earlier operation applies, the last two leaves have a common
fresh neighbor, each reached from a different earlier side leaf. -/
private theorem last_common (H : NoProgress G C x b a) (hr : 0 < r)
    (hmax : ∀ s, Nonempty (Linear G C x a s) → s ≤ r) :
    ∃ v t t', t < r-1 ∧ t' < r-1 ∧ t ≠ t' ∧
      fresh G (P.S r) (P.y r) = {v} ∧ fresh G (P.S r) (P.z (r-1)) = {v} ∧
      fresh G (P.S (r-1)) (P.z t) = {P.y r,v} ∧
      fresh G (P.S (r-1)) (P.z t') = {P.z (r-1),v} ∧ G.Adj (P.y r) (P.z (r-1)) := by
  obtain ⟨v,t,ht,hv,hat,hvt,haw⟩ := P.last_side_data H hr hmax
  obtain ⟨v',t',ht',hv',hat',hvt',-⟩ := (P.flipLast hr).last_side_data H hr hmax
  have hat' : G.Adj (P.z (r-1)) (P.z t') := by
    simpa [flipLast, Function.update_of_ne (show t' ≠ r-1 by omega)] using hat'
  have hv' : fresh G (P.S r) (P.z (r-1)) = {v'} := by simpa [flipLast] using hv'
  have hvt' : v' ∈ fresh G (P.S r) (P.z t') := by
    simpa [flipLast, Function.update_of_ne (show t' ≠ r-1 by omega)] using hvt'
  have hk : r-1 < r := by omega
  let B := P.S (r-1)
  have hb : DegreeFourLive G C x B := P.live H.initial hk.le
  have hwB := P.y_uncovered hk le_rfl
  have hw'B : P.z (r-1) ∉ covered G B := P.z_uncovered (i := r-1) le_rfl hk
  have hwW := P.y_mem H.initial (le_refl r)
  have hw'W := P.z_mem H.initial hk le_rfl
  have hwv : P.y r ≠ v := fun e => ((mem_fresh G).mp hvt).2 (e ▸ hwW)
  have hw'v : P.z (r-1) ≠ v' := fun e => ((mem_fresh G).mp hvt').2 (e ▸ hw'W)
  have hwv' : P.y r ≠ v' := fun e => ((mem_fresh G).mp hvt').2 (e ▸ hwW)
  have hw'v' : P.z (r-1) ≠ v := fun e => ((mem_fresh G).mp hvt).2 (e ▸ hw'W)
  have hwne := P.y_ne_z H.initial (le_refl r) hk
  have hL := P.previous_side_fresh H ht hwB hwv hat.symm hvt
  have hR := P.previous_side_fresh H ht' hw'B hw'v hat'.symm hvt'
  have htt : t ≠ t' := by
    rintro rfl
    rw [hL] at hR
    have hm : P.z (r-1) ∈ ({P.y r,v} : Finset V) := hR.symm ▸ mem_insert_self ..
    simp [hwne.symm,hw'v'] at hm
  have hvv : v = v' := by
    by_contra hne
    let E := insert (P.z t) B
    have hzt : P.z t ∈ covered G B := P.z_mem H.initial ht hk.le
    have hzt' : P.z t' ∈ covered G B := P.z_mem H.initial ht' hk.le
    have hL' : fresh G B (P.z t) = {P.y r,v} := hL
    have hE : DegreeFourLive G C x E :=
      .step hb hzt (P.z_out (by omega)) (by simp [hL',hwv])
    have hEq : covered G E = insert (P.y r) (insert v (covered G B)) :=
      fresh_pair_expand G hzt hL
    have hf : fresh G E (P.z t') = {P.z (r-1),v'} := by
      apply Finset.Subset.antisymm ((fresh_subset_of_subset G (subset_insert ..) _).trans hR.subset)
      intro u hu
      have hu' : u ∈ fresh G B (P.z t') := hR.symm ▸ hu
      rw [mem_fresh,hEq]
      refine ⟨((mem_fresh G).mp hu').1, ?_⟩
      rcases mem_insert.mp hu with rfl | hu
      · simp [hwne.symm,hw'v',hw'B]
      · obtain rfl := mem_singleton.mp hu
        simp [hwv'.symm,Ne.symm hne,((mem_fresh G).mp hu').2]
    have hzt'E : P.z t' ∈ covered G E := covered_mono G (subset_insert ..) hzt'
    let K := insert (P.z t') E
    have hK : DegreeFourLive G C x K :=
      .step hE hzt'E (P.z_out (by omega)) (by simp [hf,hw'v])
    have hKsub : B ⊆ K := (subset_insert (P.z t) B).trans (subset_insert (P.z t') E)
    have hKe : covered G K = insert (P.z (r-1)) (insert v' (covered G E)) :=
      fresh_pair_expand G hzt'E hf
    have hj : B.card = C.card + 1 + (r-1) := P.card_core H.initial hk.le
    have hKcard := card_le_card hKsub
    have hyK : P.y (r-1) ∉ K := by
      simp only [K,E,mem_insert,not_or]
      exact ⟨P.y_ne_z H.initial hk.le (by omega),P.y_ne_z H.initial hk.le (by omega),
        (DegreeFourLive.mem_newLeaves.mp (P.y_leaf H.initial hk.le)).2.2⟩
    have he := H.fresh_pos hK (by omega)
      (DegreeFourLive.mem_newLeaves.mpr ⟨covered_mono G hKsub (P.y_mem H.initial hk.le),
        P.y_out H.initial hk.le,hyK⟩)
    obtain ⟨u,hu⟩ := card_pos.mp he
    have hs := fresh_subset_of_subset G hKsub (P.y (r-1)) hu
    have hB := P.birth (r-1) hk
    rw [show r-1+1=r by omega] at hB
    rw [hB] at hs
    exact ((mem_fresh G).mp hu).2 (by
      rw [hKe,hEq]
      rcases mem_insert.mp hs with rfl | hs
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..))
      · obtain rfl := mem_singleton.mp hs
        exact mem_insert_self ..)
  subst v'
  exact ⟨v,t,t',ht,ht',htt,hv,hv',hL,hR,haw⟩

end Linear

/-! ### Terminal credit and the spanning tree -/

private theorem singleton_four_credit (v : V) :
    2 * (G.degree v : ℤ) - 2 ≤ degreeFourCredit G {v} := by
  rw [degreeFourCredit,covered_singleton G,card_insert_of_notMem (G.notMem_neighborFinset_self _),
    G.card_neighborFinset_eq_degree,card_singleton]
  omega

private theorem singleton_four_terminal {v : V} (ht : covered G ({v} : Finset V) = univ)
    (hd : 4 ≤ G.degree v) : 8 ≤ degreeFourCredit G {v} := by
  rw [credit_terminal G ht,card_singleton]
  have h := hd.trans_lt (G.degree_lt_card_verts v)
  omega

/-- When O7 terminates after a live sequence of length three, start instead
at the edge joining the final expanded vertex to the continuation. Its
closed neighborhood has seven vertices and at least two dead leaves. -/
private theorem short_four_seed {C : Finset V} {x b a : V}
    (P : Linear G C x a 3) (H : NoProgress G C x b a) {v : V}
    (h0 : fresh G (P.S 2) (P.z 0) = {P.y 3,v})
    (h1 : fresh G (P.S 2) (P.z 1) = {P.z 2,v})
    (h3 : fresh G (P.S 3) (P.y 3) = {v})
    (h3' : fresh G (P.S 3) (P.z 2) = {v}) (hw : G.Adj (P.y 3) (P.z 2)) :
    ∃ K : Finset V, (G.induce (K : Set V)).Connected ∧ 8 ≤ degreeFourCredit G K := by
  by_cases hdeg : ∃ u, 5 ≤ G.degree u
  · obtain ⟨u,hu⟩ := hdeg
    have hq := singleton_four_credit G u
    exact ⟨{u},singleton_connected G u,by omega⟩
  have hd (u : V) : G.degree u = 4 := by
    have hf := H.degree u
    by_contra h
    exact hdeg ⟨u,by omega⟩
  have hv : v ∉ covered G (P.S 3) := ((mem_fresh G).mp (h3.symm ▸ mem_singleton_self v)).2
  have hyv {i : ℕ} (hi : i ≤ 3) : P.y i ≠ v :=
    fun e => hv (e ▸ covered_mono G (P.sub hi le_rfl) (P.y_mem H.initial hi))
  have hzv {i : ℕ} (hi : i < 3) : P.z i ≠ v :=
    fun e => hv (e ▸ P.z_mem H.initial hi le_rfl)
  have hy12 := P.y_ne_y H.initial (by decide : 1 < 2) (by decide)
  have hy13 := P.y_ne_y H.initial (by decide : 1 < 3) (by decide)
  have hy23 := P.y_ne_y H.initial (by decide : 2 < 3) (by decide)
  have hzz01 := P.z_ne_z H.initial (by decide : 0 < 1) (by decide)
  have hzz02 := P.z_ne_z H.initial (by decide : 0 < 2) (by decide)
  have hzz12 := P.z_ne_z H.initial (by decide : 1 < 2) (by decide)
  have hyz (i j : ℕ) (hi : i ≤ 3 := by decide) (hj : j < 3 := by decide) :=
    P.y_ne_z H.initial hi hj
  have haf0 : G.Adj (P.z 0) (P.y 3) := ((mem_fresh G).mp (h0.symm ▸ mem_insert_self ..)).1
  have haf1 : G.Adj (P.z 1) (P.z 2) := ((mem_fresh G).mp (h1.symm ▸ mem_insert_self ..)).1
  have hfv2 : G.Adj (P.z 2) v :=
    ((mem_fresh G).mp (h3'.symm ▸ mem_singleton_self v)).1
  have hfyv : G.Adj (P.y 3) v := ((mem_fresh G).mp (h3.symm ▸ mem_singleton_self v)).1
  have hparent := ((mem_fresh G).mp (P.birth_mem (by decide : 2 < 3)).1).1
  have hparent' := ((mem_fresh G).mp (P.birth_mem (by decide : 2 < 3)).2).1
  have hprev := ((mem_fresh G).mp (P.birth_mem (by decide : 1 < 3)).1).1
  have hv0 : v ∈ fresh G (P.S 3) (P.z 0) := by
    exact (mem_fresh G).mpr ⟨((mem_fresh G).mp (by simp [h0] : v ∈ fresh G (P.S 2) (P.z 0))).1,hv⟩
  have h0' := P.fresh_after_side (show 0 < 1 by decide) (show 1 < 3 by decide) H haf0 hv0
  have hN1 : G.neighborFinset (P.z 1) = {P.z 2,v,P.y 1,P.y 2} := by
    apply eq_of_subset_of_card_le
    · intro u hu
      have ha := (G.mem_neighborFinset ..).mp hu
      by_cases hmem : u ∈ covered G (P.S 2)
      · rcases (P.covered_iff H.initial (by decide : 2 ≤ 3)).mp hmem with hold | ⟨i,hi,hiy⟩ | ⟨i,hi,hiz⟩
        · have hn : P.z 1 ≠ a := fun h => (hyz 0 1) (P.y0.trans h.symm)
          have hcard := P.card_core H.initial (by decide : 2 ≤ 3)
          exact (H.no_old_adj (P.live H.initial (by decide : 2 ≤ 3)) (by omega) hold
            (P.z_mem H.initial (by decide : 1 < 2) (by decide)) (P.z_out (by decide)) hn ha.symm).elim
        · subst u
          by_cases he : i ≤ 1
          · have he' := P.adj_z_prev (by decide : 1 < 3) he ha.symm
            simp [he']
          · have he' : i = 2 := by omega
            simp [he']
        · subst u
          have h' : i = 0 ∨ i = 1 := by omega
          rcases h' with rfl | rfl
          · have hfr := (mem_fresh G).mpr ⟨ha.symm,P.z_uncovered (i := 1) le_rfl (by decide : 1 < 3)⟩
            rw [h0'] at hfr
            simp [(hyz 3 1).symm,hzv (by decide : 1 < 3)] at hfr
          · exact (ha.ne rfl).elim
      · have hfr := (mem_fresh G).mpr ⟨ha,hmem⟩
        rw [h1] at hfr
        exact (mem_insert.mp hfr).elim (fun he => he ▸ mem_insert_self ..)
          (fun he => mem_insert_of_mem ((mem_singleton.mp he) ▸ mem_insert_self ..))
    · rw [G.card_neighborFinset_eq_degree,hd]
      simp [hzv (by decide : 2 < 3), (hyz 1 2).symm,(hyz 2 2).symm,
        (hyv (by decide : 1 ≤ 3)).symm,(hyv (by decide : 2 ≤ 3)).symm,hy12]
  have hN2 : G.neighborFinset (P.z 2) = {P.y 2,P.z 1,P.y 3,v} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,G.mem_neighborFinset]
      exact ⟨hparent'.symm,haf1.symm,hw.symm,hfv2⟩
    · rw [G.card_neighborFinset_eq_degree,hd]
      simp [hyz 2 1,hy23,hyv (by decide : 2 ≤ 3),(hyz 3 1).symm,hzv (by decide : 1 < 3),hyv (by decide : 3 ≤ 3)]
  have hzy : G.Adj (P.y 2) (P.z 1) := by
    apply Adj.symm
    apply (G.mem_neighborFinset ..).mp
    rw [hN1]
    simp
  let K : Finset V := {P.y 2,P.y 3}
  let A : Finset V := {P.y 1,P.y 2,P.y 3,P.z 0,P.z 1,P.z 2,v}
  have hA : A ⊆ covered G K := by
    rw [show K = {P.y 2,P.y 3} from rfl, covered_pair G hparent]
    simp only [A,insert_subset_iff,singleton_subset_iff,mem_union,G.mem_neighborFinset]
    exact ⟨.inl hprev.symm,.inr hparent.symm,.inl hparent,.inr haf0.symm,.inl hzy,.inl hparent',.inr hfyv⟩
  have hcard := card_le_card hA
  have haCard : A.card = 7 := by
    simp [A,hy12,hy13,hy23,hzz01,hzz02,hzz12,hyz 1 0,hyz 1 1,hyz 1 2,hyz 2 0,hyz 2 1,
      hyz 2 2,hyz 3 0,hyz 3 1,hyz 3 2,hyv (by decide : 1 ≤ 3),hyv (by decide : 2 ≤ 3),
      hyv (by decide : 3 ≤ 3),hzv (by decide : 0 < 3),hzv (by decide : 1 < 3),hzv (by decide : 2 < 3)]
  have hdead : ({P.z 1,P.z 2} : Finset V) ⊆ dead G K := by
    simp only [insert_subset_iff,singleton_subset_iff]
    constructor
    · refine (mem_dead G).mpr ⟨hA (by simp [A]),by simp [K,(hyz 2 1).symm,(hyz 3 1).symm],?_⟩
      apply sdiff_eq_empty_iff_subset.mpr
      rw [hN1]
      exact (by simp [A,insert_subset_iff] : _ ⊆ A).trans hA
    · refine (mem_dead G).mpr ⟨hA (by simp [A]),by simp [K,(hyz 2 2).symm,(hyz 3 2).symm],?_⟩
      apply sdiff_eq_empty_iff_subset.mpr
      rw [hN2]
      exact (by simp [A,insert_subset_iff] : _ ⊆ A).trans hA
  have hdc := card_le_card hdead
  rw [show ({P.z 1,P.z 2} : Finset V).card = 2 by simp [hzz12]] at hdc
  rw [haCard] at hcard
  refine ⟨K,?_,?_⟩
  · rw [show K = {P.y 2,P.y 3} from rfl,Finset.coe_insert,Finset.coe_singleton]
    exact G.induce_pair_connected_of_adj hparent
  · have hK : K.card = 2 := by simp [K,hy23]
    rw [degreeFourCredit,hK]
    omega


private theorem degreeFour_step (hc : G.Connected) (hd : ∀ v, 4 ≤ G.degree v)
    {C : Finset V} (hC : (G.induce (C : Set V)).Connected) (ht : covered G C ≠ univ) :
    ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧ C.card < D.card ∧
      degreeFourCredit G C ≤ degreeFourCredit G D ∧
      (covered G D = univ → degreeFourCredit G C + 2 ≤ degreeFourCredit G D ∨
        ∃ K : Finset V, (G.induce (K : Set V)).Connected ∧ 8 ≤ degreeFourCredit G K) := by
  classical
  by_cases hp : ∃ D, DegreeFourProgress G C D
  · obtain ⟨D,hD⟩ := hp
    exact ⟨D,hD.connected,hD.grows,hD.credit,fun h => .inl (hD.terminal h)⟩
  obtain h | ⟨hsmall,x,b,a,hs,hf⟩ := degreeFour_start_or_progress G hc hC ht hd
  · exact (hp h).elim
  let H : NoProgress G C x b a := ⟨hs,hC,hsmall,hd,fun D hD => hp ⟨D,hD⟩⟩
  obtain ⟨r,hr,⟨P⟩,hmax⟩ := exists_longest_linear G hs hf
  obtain ⟨v,t,t',ht,ht',htt,hv,hv',hL,hR,hw⟩ := P.last_common H hr hmax
  have hk : r-1 < r := by omega
  let F : Finset V := {P.y r,P.z (r-1),P.z t,P.z t'}
  have hF : F ⊆ DegreeFourLive.newLeaves G C (P.S r) := by
    simp only [F,insert_subset_iff,singleton_subset_iff]
    exact ⟨P.y_leaf hs le_rfl,P.z_leaf hs hk le_rfl,P.z_leaf hs (by omega) le_rfl,
      P.z_leaf hs (by omega) le_rfl⟩
  have hFcard : F.card = 4 := by
    simp [F,P.y_ne_z hs (le_refl r) hk,P.y_ne_z hs (le_refl r) (show t < r by omega),
      P.y_ne_z hs (le_refl r) (show t' < r by omega),
      (P.z_ne_z hs ht hk).symm,(P.z_ne_z hs ht' hk).symm,
      show P.z t ≠ P.z t' by
        rcases lt_or_gt_of_ne htt with h | h
        · exact P.z_ne_z hs h (by omega)
        · exact (P.z_ne_z hs h (by omega)).symm]
  have hout : v ∉ covered G (P.S r) := ((mem_fresh G).mp (hv.symm ▸ mem_singleton_self v)).2
  have hside {i : ℕ} {w : V} (hw : w ∈ covered G (P.S r))
      (he : fresh G (P.S (r-1)) (P.z i) = {w,v}) : fresh G (P.S r) (P.z i) = {v} := by
    have hsub := fresh_subset_of_subset G (P.sub hk.le le_rfl) (P.z i)
    rw [he] at hsub
    apply Finset.Subset.antisymm _ (singleton_subset_iff.mpr ?_)
    · intro u hu
      exact (mem_insert.mp (hsub hu)).resolve_left (fun e => ((mem_fresh G).mp hu).2 (e.symm ▸ hw))
    · exact (mem_fresh G).mpr ⟨((mem_fresh G).mp (by simp [he] :
        v ∈ fresh G (P.S (r-1)) (P.z i))).1,hout⟩
  have hfresh (u : V) (hu : u ∈ F) : fresh G (P.S r) u = {v} := by
    simp only [F,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hv
    · exact hv'
    · exact hside (P.y_mem hs le_rfl) hL
    · exact hside (P.z_mem hs hk le_rfl) hR
  obtain ⟨hD,hcD,hgain,hfinish⟩ :=
    degreeFour_O7 G (P.live hs le_rfl) hs hC hF (mem_insert_self ..) hFcard.ge hfresh
  refine ⟨_,hD,hcD,hgain,fun hterm => ?_⟩
  have hcount := (P.live hs (le_refl r)).newLeaves_card hs
  have hcard := P.card_core hs (le_refl r)
  have hfinal := hfinish hterm
  by_cases hlong : 4 ≤ r
  · exact .inl (by omega)
  · have hshort : r = 3 := by omega
    subst r
    rcases (show (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr (short_four_seed G P H hL hR hv hv' hw)
    · let Q := P.flipLast hr
      have hQ0 : fresh G (Q.S 2) (Q.z 0) = {Q.y 3,v} := by simpa [Q,Linear.flipLast] using hR
      have hQ1 : fresh G (Q.S 2) (Q.z 1) = {Q.z 2,v} := by simpa [Q,Linear.flipLast] using hL
      have hQ3 : fresh G (Q.S 3) (Q.y 3) = {v} := by simpa [Q,Linear.flipLast] using hv'
      have hQ3' : fresh G (Q.S 3) (Q.z 2) = {v} := by simpa [Q,Linear.flipLast] using hv
      have hwQ : G.Adj (Q.y 3) (Q.z 2) := by simpa [Q,Linear.flipLast] using hw.symm
      exact .inr (short_four_seed G Q H hQ0 hQ1 hQ3 hQ3' hwQ)

private theorem grow_four_from_eight (hc : G.Connected) (hd : ∀ v, 4 ≤ G.degree v)
    (C : Finset V) (hC : (G.induce (C : Set V)).Connected) (hb : 8 ≤ degreeFourCredit G C) :
    ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧ covered G D = univ ∧
      8 ≤ degreeFourCredit G D := by
  induction C using (measure (fun C : Finset V => Fintype.card V - C.card)).wf.induction with
  | h C ih =>
    by_cases h : covered G C = univ
    · exact ⟨C,hC,h,hb⟩
    · obtain ⟨D,hD,hcard,hgain,-⟩ := degreeFour_step G hc hd hC h
      have hle := card_le_univ D
      exact ih D (by change Fintype.card V - D.card < Fintype.card V - C.card; omega)
        hD (hb.trans hgain)

private theorem grow_four_from_six (hc : G.Connected) (hd : ∀ v, 4 ≤ G.degree v)
    (C : Finset V) (hC : (G.induce (C : Set V)).Connected) (hb : 6 ≤ degreeFourCredit G C)
    (hf : covered G C = univ → 8 ≤ degreeFourCredit G C) :
    ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧ covered G D = univ ∧
      8 ≤ degreeFourCredit G D := by
  induction C using (measure (fun C : Finset V => Fintype.card V - C.card)).wf.induction with
  | h C ih =>
    by_cases h : covered G C = univ
    · exact ⟨C,hC,h,hf h⟩
    · obtain ⟨D,hD,hcard,hgain,hend⟩ := degreeFour_step G hc hd hC h
      by_cases h : covered G D = univ
      · rcases hend h with h' | ⟨K,hK,hK'⟩
        · exact ⟨D,hD,h,by omega⟩
        · exact grow_four_from_eight G hc hd K hK hK'
      · have hle := card_le_univ D
        exact ih D (by change Fintype.card V - D.card < Fintype.card V - C.card; omega)
          hD (hb.trans hgain) (fun he => (h he).elim)

/-- The connected dominating set form of Kleitman–West's degree-four bound. -/
theorem degreeFour_domination (hc : G.Connected) (hd : ∀ v, 4 ≤ G.degree v) :
    ∃ D : Finset V, IsConnectedDominating G D ∧ 8 + 5 * D.card ≤ 3 * Fintype.card V := by
  obtain ⟨r⟩ := hc.nonempty
  have hr := hd r
  have hb := singleton_four_credit G r
  obtain ⟨D,hD,hcover,hcredit⟩ := grow_four_from_six G hc hd {r}
    (singleton_connected G r) (by omega) (fun h => singleton_four_terminal G h hr)
  refine ⟨D,⟨hD,?_⟩,?_⟩
  · intro v
    exact (mem_covered G).mp (hcover.symm ▸ mem_univ v)
  · rw [credit_terminal G hcover] at hcredit
    omega

/-- **Kleitman–West, Theorem 4** (`ext:kw4`). The seven augmentation rules
preserve the degree-four potential. A finite maximal linear sequence supplies
the later rules. The last operation or a new initial edge supplies the
additive constant. -/
theorem degreeFour (V : Type*) [Fintype V] : DegreeFourBound V := by
  classical
  intro G _ hc hd
  obtain ⟨r⟩ := hc.nonempty
  have hn := (hd r).trans_lt (G.degree_lt_card_verts r)
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D,hD,hcost⟩ := degreeFour_domination G hc hd
  obtain ⟨F,hFG,hF,hL⟩ := tree_of_connected_dominating G D hD
  refine ⟨F,hFG,hF,?_⟩
  have hcount := (Nat.cast_le (α := ℚ)).mpr hL
  rw [Nat.cast_sub (card_le_univ D)] at hcount
  have hcost' : 8 + 5 * (D.card : ℚ) ≤ 3 * Fintype.card V := by exact_mod_cast hcost
  linarith only [hcount,hcost']


end ManyLeaves.Literature.KleitmanWest
