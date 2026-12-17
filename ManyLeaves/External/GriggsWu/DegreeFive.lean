module

public import ManyLeaves.External.GriggsWu.Bounds
public import ManyLeaves.External.GriggsWu.Saw
public import ManyLeaves.External.GriggsWu.TwoContacts
public import ManyLeaves.External.GriggsWu.TwoCommon
public import ManyLeaves.External.GriggsWu.OneCommon
import Mathlib.Tactic.Linarith

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All expansion rules except the one-common-vertex case of O5 give a
credit-preserving enlargement of the core. -/
theorem progress_or_one_common (hc : G.Connected) (hd : ∀ v, 5 ≤ G.degree v)
    {C : Finset V} (hC : (G.induce (C : Set V)).Connected) (ht : covered G C ≠ univ) :
    Progress G C ∨
      (∀ r ∈ covered G C, (fresh G C r).card ≤ 1) ∧
        (∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card) ∧
        ∃ u, ThreeContactOverlap G C u 1 := by
  by_cases hn : Progress G C
  · exact .inl hn
  have htwo (r : V) (hr : r ∈ covered G C) : (fresh G C r).card ≤ 2 := by
    by_contra! ht
    exact hn (three_split G hr ht)
  by_cases hK : ∃ r ∈ covered G C, (fresh G C r).card = 2
  · obtain ⟨r,hr,hf⟩ := hK
    exact .inl (two_split G hd htwo hr hf)
  have hs (r : V) (hr : r ∈ covered G C) : (fresh G C r).card ≤ 1 := by
    have hb := htwo r hr
    by_contra! h
    exact hK ⟨r,hr,by omega⟩
  obtain ⟨x,hx,y,hy⟩ := exists_boundary_edge G hc hC ht
  obtain ⟨hxy,hyC⟩ := (mem_fresh G).mp hy
  have hyT : 0 < (touching G C y).card := card_pos.mpr ⟨x,(mem_touching G).mpr ⟨hxy.symm,hx⟩⟩
  let P (k : ℕ) := ∃ v ∉ covered G C, (touching G C v).card = k ∧ 0 < k
  have hP : ∃ k, P k := ⟨_,y,hyC,rfl,hyT⟩
  obtain ⟨v,hv,hvN,hvp⟩ := Nat.find_spec hP
  have hvT : 0 < (touching G C v).card := hvN.symm ▸ hvp
  have hmin (w : V) (hw : w ∉ covered G C) (hwT : 0 < (touching G C w).card) :
      (touching G C v).card ≤ (touching G C w).card :=
    hvN.trans_le (Nat.find_min' hP ⟨w,hw,rfl,hwT⟩)
  have hvd := hd v
  have hpart := touching_partition G C v
  have hupper : (touching G C v).card ≤ 3 := by
    by_contra! h
    by_cases h4 : (touching G C v).card = 4
    · exact hn (four_touches G hd hs (fun w hw hp => h4 ▸ hmin w hw hp) hv h4)
    · exact hn (five_touches G hs hv (by omega))
  have hlower : 2 ≤ (touching G C v).card := by
    by_contra! h
    exact hn (star_progress G hs hv hvT (by omega) (by omega))
  have hv5 : G.degree v = 5 := by
    by_contra h
    exact hn (star_progress G hs hv hvT (by omega) (by omega))
  by_cases h2 : (touching G C v).card = 2
  · exact .inl (two_contacts G hd hs hv h2 hv5 (fun w hw hp => hlower.trans (hmin w hw hp)))
  have h3 : (touching G C v).card = 3 := by omega
  have hmin3 (w : V) (hw : w ∉ covered G C) (hp : 0 < (touching G C w).card) :
      3 ≤ (touching G C w).card := h3 ▸ hmin w hw hp
  obtain ⟨k, hk, hk', hov⟩ := three_contact_overlap G hd hs hn hv h3 hv5 hmin3
  by_cases h : k = 1
  · exact .inr ⟨hs,hmin3,v,h ▸ hov⟩
  · have he : k = 2 := by omega
    exact .inl (two_common_progress G hd hs hmin3 (he ▸ hov))

private theorem grow_to_cover
    (hstep : ∀ C : Finset V, (G.induce (C : Set V)).Connected →
      covered G C ≠ univ → Progress G C)
    (C : Finset V) (hc : (G.induce (C : Set V)).Connected) :
    ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧ covered G D = univ ∧
      credit G C ≤ credit G D := by
  induction C using (measure fun C : Finset V => Fintype.card V - C.card).wf.induction with
  | h C ih =>
    by_cases ht : covered G C = univ
    · exact ⟨C,hc,ht,le_rfl⟩
    obtain ⟨D,hD,hg,hcredit⟩ := hstep C hc ht
    have hle := card_le_univ D
    obtain ⟨E,hE,hEt,hEc⟩ := ih D (by
      change Fintype.card V - D.card < Fintype.card V - C.card
      omega) (hD.connected hc)
    exact ⟨E,hE,hEt,hcredit.trans hEc⟩

/-- The initialization, potential-preserving induction and terminal rounding
from Griggs–Wu, Theorem 2, given the local expansion lemma. -/
theorem leaf_bound_of_progress (hc : G.Connected) (hd : ∀ v, 5 ≤ G.degree v)
    (hstep : ∀ C : Finset V, (G.induce (C : Set V)).Connected →
      covered G C ≠ univ → Progress G C) :
    HasLeafBound G ((Fintype.card V : ℚ) / 2 + 2) := by
  obtain ⟨r,hr,hrOdd⟩ := initial_star G hc hd
  obtain ⟨C,hC,ht,hcredit⟩ := grow_to_cover G hstep {r} (singleton_connected G r)
  have hn := (hd r).trans_lt (G.degree_lt_card_verts r)
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdom : IsConnectedDominating G C :=
    ⟨hC,fun v => (mem_covered G).mp (ht.symm ▸ mem_univ v)⟩
  obtain ⟨F,hFG,hF,hL⟩ := tree_of_connected_dominating G C hdom
  rw [credit_terminal G ht] at hcredit
  have hsize : 2 * C.card + 4 ≤ Fintype.card V := by
    by_cases h : Odd (Fintype.card V)
    · have hbig := hrOdd h
      obtain ⟨k,hk⟩ := h
      omega
    · have hEven : Even (Fintype.card V) := Nat.not_odd_iff_even.mp h
      obtain ⟨k,hk⟩ := hEven
      omega
  refine ⟨F,hFG,hF,?_⟩
  have hcount := (Nat.cast_le (α := ℚ)).mpr hL
  rw [Nat.cast_sub (card_le_univ C)] at hcount
  have hs : 2 * (C.card : ℚ) + 4 ≤ Fintype.card V := by exact_mod_cast hsize
  linarith only [hs,hcount]

/-- Griggs–Wu, Theorem 2. The source's expansion argument gives a spanning
tree with at least half the graph's order plus two leaves. -/
theorem leaf_bound (hc : G.Connected) (hd : ∀ v, 5 ≤ G.degree v) :
    HasLeafBound G ((Fintype.card V : ℚ) / 2 + 2) := by
  apply leaf_bound_of_progress G hc hd
  intro C hC ht
  rcases progress_or_one_common G hc hd hC ht with h | ⟨hs,hm,u,hov⟩
  · exact h
  · exact one_common_progress G hd hs hm hov

/-- The exact-minimum specialization of Griggs–Wu, Theorem 2. -/
theorem degreeFive (V : Type*) [Fintype V] : DegreeFiveBound V := by
  classical
  intro G _ hc hmin
  exact leaf_bound G hc fun v => hmin ▸ G.minDegree_le_degree v

end ManyLeaves.Literature.GriggsWu
