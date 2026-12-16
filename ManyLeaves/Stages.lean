module

public import ManyLeaves.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section
open SimpleGraph Finset
namespace ManyLeaves

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r : V} {C D : Finset V} {p q : ℕ}

/-- Cross-multiplied bound on the cost in core vertices per newly covered vertex. -/
def Efficient (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℕ) (C D : Finset V) : Prop :=
  p * D.card + q * (covered G C).card ≤ p * C.card + q * (covered G D).card

def Stable (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (p q : ℕ) (C : Finset V) : Prop :=
  ∀ D, Core G r D → C ⊆ D → Efficient G p q C D → D.card ≤ C.card

/-- For existence, maximize the size of an affordable connected extension of the starting core. -/
theorem saturate (hC : Core G r C) (p q : ℕ) :
    ∃ D, Core G r D ∧ C ⊆ D ∧ Efficient G p q C D ∧ Stable G r p q D := by
  classical
  let candidates := (univ : Finset (Finset V)).filter
    (fun D => Core G r D ∧ C ⊆ D ∧ Efficient G p q C D)
  have hstart : C ∈ candidates := mem_filter.mpr ⟨mem_univ _, hC, Subset.rfl, le_rfl⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image candidates Finset.card ⟨C, hstart⟩
  obtain ⟨hcore, hsub, hcost⟩ : Core G r D ∧ C ⊆ D ∧ Efficient G p q C D := by
    exact (mem_filter.mp hD).2
  refine ⟨D, hcore, hsub, hcost, fun E he hDE hc => hmax E ?_⟩
  have hCE : Efficient G p q C E := by unfold Efficient at *; omega
  exact mem_filter.mpr ⟨mem_univ _, he, hsub.trans hDE, hCE⟩

def freshNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (w : V) : Finset V :=
  G.neighborFinset w \ covered G C

theorem coverage_gain {S : Finset V} (hCD : C ⊆ D) (hfresh : Disjoint (covered G C) S)
    (hS : S ⊆ covered G D) : (covered G C).card + S.card ≤ (covered G D).card := by
  rw [← card_union_of_disjoint hfresh]
  exact card_le_card (union_subset (covered_mono hCD) hS)

theorem efficient_of_gain {k m : ℕ} (hsize : D.card ≤ C.card + k)
    (hg : (covered G C).card + m ≤ (covered G D).card)
    (hfit : p*k ≤ q*m) : Efficient G p q C D := by
  have ha := Nat.mul_le_mul_left p hsize
  have hb := Nat.mul_le_mul_left q hg
  simp only [Nat.mul_add] at ha hb
  unfold Efficient
  omega

private theorem no_gain (hs : Stable G r p q C) (hd : Core G r D) (hsub : C ⊆ D)
    (gain : Efficient G p q C D ∧ (covered G C).card < (covered G D).card) : False := by
  obtain rfl := eq_of_subset_of_card_le hsub (hs D hd hsub gain.1)
  exact lt_irrefl _ gain.2

private theorem fresh_subset {w : V} (hw : w ∈ D) : freshNeighbors G C w ⊆ covered G D := by
  intro v hv
  exact mem_covered.mpr (.inr ⟨w, hw, (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1⟩)

private theorem fresh_disjoint (w : V) : Disjoint (covered G C) (freshNeighbors G C w) :=
  Finset.disjoint_sdiff

theorem e2_gain {l : V} :
    (covered G C).card + (freshNeighbors G C l).card ≤ (covered G (insert l C)).card :=
  coverage_gain (subset_insert l C) (fresh_disjoint l) (fresh_subset (mem_insert_self l C))

theorem two_insert {l w : V} (hc : Core G r C) (hl : l ∈ covered G C)
    (hlw : G.Adj l w) : Core G r (insert w (insert l C)) :=
  (hc.insert hl).insert (mem_covered.mpr (.inr ⟨l, mem_insert_self .., hlw⟩))

theorem e1_gain {l w : V} (hw : w ∉ covered G C) :
    (covered G C).card + ((freshNeighbors G C w).card + 1) ≤
      (covered G (insert w (insert l C))).card := by
  let D := insert w (insert l C)
  have hsub : C ⊆ D := (subset_insert l C).trans (subset_insert ..)
  have hdis : Disjoint (covered G C) (insert w (freshNeighbors G C w)) := by
    simpa [Finset.disjoint_insert_right, hw] using fresh_disjoint (G := G) (C := C) w
  have hg := coverage_gain hsub hdis (insert_subset (subset_covered D (mem_insert_self ..))
    (fresh_subset (mem_insert_self w (insert l C))))
  have hnot : w ∉ freshNeighbors G C w := by simp [freshNeighbors]
  rw [card_insert_of_notMem hnot] at hg
  omega

theorem e3_gain {l u w : V} (hw : w ∉ covered G (covered G C)) :
    (covered G C).card + (G.degree w + 1) ≤
      (covered G (insert w (insert u (insert l C)))).card := by
  let B := covered G C
  let D := insert w (insert u (insert l C))
  have hsub : C ⊆ D := ((subset_insert l C).trans (subset_insert u _)).trans (subset_insert w _)
  have hdis : Disjoint B (insert w (G.neighborFinset w)) := by
    refine disjoint_left.mpr fun x hx hx' => hw ?_
    rcases mem_insert.mp hx' with rfl | h
    · exact subset_covered _ hx
    · exact mem_covered.mpr (.inr ⟨x, hx, ((G.mem_neighborFinset _ _).mp h).symm⟩)
  have hnew : insert w (G.neighborFinset w) ⊆ covered G D := by
    refine insert_subset (subset_covered D (mem_insert_self ..)) (fun x hx => ?_)
    exact mem_covered.mpr (.inr ⟨w, mem_insert_self .., (G.mem_neighborFinset _ _).mp hx⟩)
  have hg := coverage_gain hsub hdis hnew
  rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree] at hg
  omega

/-- Each affordable extension both meets the stage budget and strictly increases coverage. -/
private theorem affordable_gain {k m : ℕ} (size : D.card ≤ C.card + k)
    (gain : (covered G C).card + m ≤ (covered G D).card) (pos : 0 < m) (fit : p*k ≤ q*m) :
    Efficient G p q C D ∧ (covered G C).card < (covered G D).card :=
  ⟨efficient_of_gain size gain fit, by omega⟩

theorem e1_affordable {l w : V} {a : ℕ} (hw : w ∉ covered G C)
    (fresh : a < (freshNeighbors G C w).card) (fit : p*2 ≤ q*(a+2)) :
    let D := insert w (insert l C)
    Efficient G p q C D ∧ (covered G C).card < (covered G D).card := by
  have := e1_gain (l := l) hw
  have := card_insert_le l C
  have := card_insert_le w (insert l C)
  exact affordable_gain (by omega) (by omega) (by omega) fit

theorem e2_affordable {l : V} {b : ℕ} (fresh : b < (freshNeighbors G C l).card)
    (fit : p ≤ q*(b+1)) :
    let D := insert l C
    Efficient G p q C D ∧ (covered G C).card < (covered G D).card := by
  have := e2_gain (G := G) (C := C) (l := l)
  exact affordable_gain (card_insert_le ..) (m := b+1) (by omega) (by omega) (by simpa using fit)

theorem e3_affordable {l u w : V} {δ : ℕ} (hw : w ∉ covered G (covered G C))
    (degree : δ ≤ G.degree w) (fit : p*3 ≤ q*(δ+1)) :
    let D := insert w (insert u (insert l C))
    Efficient G p q C D ∧ (covered G C).card < (covered G D).card := by
  have := e3_gain (l := l) (u := u) hw
  have := card_insert_le l C
  have := card_insert_le u (insert l C)
  have := card_insert_le w (insert u (insert l C))
  exact affordable_gain (by omega) (by omega) (by omega) fit

/-- Conditions excluded when the stage has exhausted its legal moves. -/
structure Exhausted (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (a b : ℕ) (stageZero : Bool) : Prop where
  e2 : ∀ l ∈ covered G C, (freshNeighbors G C l).card ≤ b
  e1 : ∀ l ∈ covered G C, ∀ w ∉ covered G C, G.Adj l w → (freshNeighbors G C w).card ≤ a
  e3 : stageZero = true → ∀ l ∈ covered G C, ∀ u, G.Adj l u →
    ∀ w, G.Adj u w → w ∈ covered G (covered G C)

theorem Stable.exhausted {a b δ : ℕ} {zero : Bool} (hc : Core G r C) (hs : Stable G r p q C)
    (hmin : ∀ v, δ ≤ G.degree v)
    (ha : p*2 ≤ q*(a+2)) (hb : p ≤ q*(b+1)) (hz : zero = true → p*3 ≤ q*(δ+1)) :
    Exhausted G C a b zero := by
  constructor
  · intro l hl
    by_contra! hn
    exact no_gain hs (hc.insert hl) (subset_insert ..) (e2_affordable hn hb)
  · intro l hl w hw hlw
    by_contra! hn
    exact no_gain hs (two_insert hc hl hlw) ((subset_insert l C).trans (subset_insert ..))
      (e1_affordable hw hn ha)
  · intro hzero l hl u hlu w huw
    by_contra hw
    have hd := (two_insert hc hl hlu).insert
      (mem_covered.mpr (.inr ⟨u, mem_insert_self .., huw⟩))
    exact no_gain hs hd (((subset_insert l C).trans (subset_insert u _)).trans (subset_insert w _))
      (e3_affordable hw (hmin w) (hz hzero))

/-- E3 at stage zero brings every vertex within two edges of the expanded core. -/
theorem stage_zero_covers_twice {a b : ℕ} (hc : Core G r C) (hs : Exhausted G C a b true)
    (hG : G.Connected) : ∀ v, v ∈ covered G (covered G C) := by
  intro v
  by_contra hv
  let B := covered G C
  let Q := covered G B
  have hr : r ∈ Q := subset_covered _ (subset_covered _ hc.root_mem)
  obtain ⟨path⟩ := hG r v
  obtain ⟨d, _, hu, hw⟩ := path.exists_boundary_dart (Q : Set V) hr hv
  have huB : d.fst ∉ B := fun h => hw (mem_covered.mpr (.inr ⟨d.fst, h, d.adj⟩))
  obtain ⟨l, hl, hlu⟩ := (mem_covered.mp hu).resolve_left huB
  exact hw (hs.e3 rfl l hl d.fst hlu d.snd d.adj)

/-- Lemma 4(b), counting neighbors on the unexpanded boundary. -/
theorem outside_boundary_neighbors {δ a b : ℕ} {zero : Bool} (hmin : ∀ v, δ ≤ G.degree v)
    (hdom : ∀ v, v ∈ covered G (covered G C)) (hs : Exhausted G C a b zero)
    {w : V} (hwB : w ∉ covered G C) :
    δ-a ≤ ((covered G C \ C).bipartiteAbove G.Adj w).card := by
  let B := covered G C
  let Y := B \ C
  change δ-a ≤ (Y.bipartiteAbove G.Adj w).card
  obtain ⟨l, hl, hlw⟩ := (mem_covered.mp (hdom w)).resolve_left hwB
  have hcap := hs.e1 l hl w hwB hlw
  have hsplit : G.neighborFinset w ⊆ Y.bipartiteAbove G.Adj w ∪ freshNeighbors G C w := by
    intro x hx
    have hwx := (G.mem_neighborFinset _ _).mp hx
    by_cases h : x ∈ B
    · apply mem_union_left
      have hxC : x ∉ C := fun hxC => hwB (mem_covered.mpr (.inr ⟨x, hxC, hwx.symm⟩))
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h, hxC⟩, hwx⟩
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)
  have hdegree := (card_le_card hsplit).trans (card_union_le ..)
  rw [G.card_neighborFinset_eq_degree] at hdegree
  have := hmin w
  omega

/-- Count edges from outside to the covered boundary, using the minimum degree hypothesis. -/
theorem boundary_count {δ a b : ℕ} {zero : Bool} (hmin : ∀ v, δ ≤ G.degree v)
    (hdom : ∀ v, v ∈ covered G (covered G C)) (hs : Exhausted G C a b zero) :
    (δ-a) * (Fintype.card V - (covered G C).card) ≤ b * ((covered G C).card - C.card) := by
  let B := covered G C
  let Y := B \ C
  let Z := univ \ B
  have hlo (w : V) (hw : w ∈ Z) : δ-a ≤ (Y.bipartiteAbove G.Adj w).card :=
    outside_boundary_neighbors hmin hdom hs (mem_sdiff.mp hw).2
  have hhi (l : V) (hl : l ∈ Y) : (Z.bipartiteBelow G.Adj l).card ≤ b := by
    apply le_trans _ (hs.e2 l (mem_sdiff.mp hl).1)
    apply card_le_card
    intro w hw
    obtain ⟨hwZ, hwl⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hwl.symm, (mem_sdiff.mp hwZ).2⟩
  have h := Finset.card_nsmul_le_card_nsmul G.Adj hlo hhi
  simpa [Z, Y, B, Finset.card_sdiff_of_subset (subset_covered (G := G) C), Nat.mul_comm,
    Finset.card_sdiff_of_subset (Finset.subset_univ _)] using h

end ManyLeaves
