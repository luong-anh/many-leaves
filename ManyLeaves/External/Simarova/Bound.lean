module

public import ManyLeaves.External.Simarova.DistanceTwo
public import ManyLeaves.External.Simarova.SingleContact

@[expose] public section
namespace ManyLeaves.Literature.Simarova

/-- **Simarova** (`ext:sim6`). The original result assumes minimum degree exactly six. -/
def DegreeSixBound (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → G.minDegree = 6 →
    HasLeafBound G ((11 / 21 : ℚ) * Fintype.card V)

open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (Expands touching touching_partition mem_touching)

/-- The initial star can be extended until the graph is covered or every
remaining expansion would cost potential. -/
theorem exists_maximal_credit_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : ∀ v, 6 ≤ G.degree v) :
    ∃ C : Finset V, (G.induce (C : Set V)).Connected ∧ 13 ≤ credit G C ∧ ¬ Progress G C := by
  obtain ⟨r⟩ := hc.nonempty
  have grow (C : Finset V) (hC : (G.induce (C : Set V)).Connected) :
      ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧ credit G C ≤ credit G D ∧
        ¬ Progress G D := by
    induction C using (measure fun C : Finset V => Fintype.card V - (covered G C).card).wf.induction with
    | h C ih =>
      by_cases h : Progress G C
      · obtain ⟨D,hCD,hlt,hcredit⟩ := h
        have hle := card_le_univ (covered G D)
        obtain ⟨E,hE,hDE,hstop⟩ := ih D (by
          change Fintype.card V - (covered G D).card < Fintype.card V - (covered G C).card
          omega) (hCD.connected hC)
        exact ⟨E,hE,hcredit.trans hDE,hstop⟩
      · exact ⟨C,hC,le_rfl,h⟩
  obtain ⟨C,hC,hcredit,hstop⟩ := grow {r} (singleton_connected G r)
  exact ⟨C,hC,(initial_credit G r (hd r)).trans hcredit,hstop⟩

/-- The two configurations left when the elementary expansions and the
single-contact expansions are exhausted. The first has vertices at distance
two from the covered set. The second has abundant old contacts and a covered
vertex with two outside neighbors. -/
theorem stalled_alternatives {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : ∀ v, 6 ≤ G.degree v) {C : Finset V} (hC : (G.induce (C : Set V)).Connected)
    (hn : ¬ Progress G C) (ht : covered G C ≠ univ) :
    (∃ r ∈ covered G C, ∃ a ∈ fresh G C r, ∃ b, G.Adj a b ∧ (touching G C b).card = 0) ∨
      (∀ a ∉ covered G C, 3 ≤ (touching G C a).card) ∧
        (∀ r ∈ covered G C, (fresh G C r).card ≤ 2) ∧
        ∃ r ∈ covered G C, (fresh G C r).card = 2 := by
  by_cases h : ∀ v ∉ covered G C, 0 < (touching G C v).card
  · have htwo (r : V) (hr : r ∈ covered G C) : (fresh G C r).card ≤ 2 := by
      by_contra! hh
      exact hn (three_children G hr hh)
    refine .inr ⟨fun a ha => ?_,htwo,?_⟩
    · have := outside_degree_le_three G hd hn ha (h a ha)
      have := touching_partition G C a
      have := hd a
      omega
    · by_contra! hnone
      exact hn (single_contact_progress G hd (fun r hr => by
        have := htwo r hr
        have := hnone r hr
        omega) h ht)
  · push Not at h
    obtain ⟨v,hv,hzero⟩ := h
    obtain ⟨r⟩ := hC.nonempty
    let S : Set V := {w | w ∈ covered G C ∨ 0 < (touching G C w).card}
    have hr : r.val ∈ S := .inl (sub_covered G C r.property)
    have hv' : v ∉ S := fun h => h.elim hv (Nat.not_lt_of_ge hzero)
    obtain ⟨p⟩ := hc r.val v
    obtain ⟨e,_,ha,hb⟩ := p.exists_boundary_dart S hr hv'
    have hbzero : (touching G C e.snd).card = 0 := by
      by_contra hpos
      exact hb (.inr (Nat.pos_of_ne_zero hpos))
    have hbC : e.snd ∉ covered G C := fun h => hb (.inl h)
    have haC : e.fst ∉ covered G C := by
      intro h
      have htouch := (mem_touching G).mpr ⟨e.adj.symm,h⟩
      exact notMem_empty _ (card_eq_zero.mp hbzero ▸ htouch)
    obtain ⟨w,hw⟩ := card_pos.mp (ha.resolve_left haC)
    obtain ⟨haw,hwC⟩ := (mem_touching G).mp hw
    exact .inl ⟨w,hwC,e.fst,(GriggsWu.mem_fresh G).mpr
      ⟨haw.symm,haC⟩,e.snd,e.adj,hbzero⟩

/-- Assembling Simarova's argument from the two remaining expansion obligations.
The distance-two moves must preserve the potential. At a stalled state with
two-neighbor pairs, the completion may spend the loss charged in Section 6. -/
theorem leaf_bound_of_completion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : ∀ v, 6 ≤ G.degree v)
    (hlocal : ∀ {C : Finset V} {r a b : V}, r ∈ covered G C → a ∈ fresh G C r →
      G.Adj a b → (touching G C b).card = 0 → Progress G C)
    (hglobal : ∀ {C : Finset V}, ¬ Progress G C →
      (∀ a ∉ covered G C, 3 ≤ (touching G C a).card) →
      (∀ r ∈ covered G C, (fresh G C r).card ≤ 2) →
      ∃ D : Finset V, ∃ x y z : ℕ, Expands G C D ∧ covered G D = univ ∧
        credit G C - (2 * (y : ℤ) + z) ≤ credit G D ∧
        3 * x + 4 * y + 5 * z ≤ Fintype.card V ∧ 2 * y + z ≤ 2 * x) :
    HasLeafBound G ((11 / 21 : ℚ) * Fintype.card V) := by
  obtain ⟨r⟩ := hc.nonempty
  have hcard := (hd r).trans_lt (G.degree_lt_card_verts r)
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨C,hC,hcredit,hstop⟩ := exists_maximal_credit_cover G hc hd
  by_cases hcov : covered G C = univ
  · exact leaf_bound_of_terminal G hC hcov (x := 0) (y := 0) (z := 0)
      (by omega) (by omega) (by decide)
  rcases stalled_alternatives G hc hd hC hstop hcov with ⟨r,hr,a,ha,b,hab,hb⟩ | ⟨ht,hs,_⟩
  · exact (hstop (hlocal hr ha hab hb)).elim
  obtain ⟨D,x,y,z,hex,hcov',hcredit',hsize,hcount⟩ := hglobal hstop ht hs
  exact leaf_bound_of_terminal G (hex.connected hC) hcov' (by omega) hsize hcount

end ManyLeaves.Literature.Simarova
