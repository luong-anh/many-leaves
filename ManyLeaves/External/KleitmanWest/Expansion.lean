module

public import ManyLeaves.External.SpanningTree
public import ManyLeaves.External.Domination
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.Linarith

@[expose] public section
open Finset SimpleGraph

namespace ManyLeaves.Literature.KleitmanWest

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices covered by the expanded vertices of the partial tree. -/
def covered (C : Finset V) : Finset V :=
  C ∪ univ.filter fun v => ∃ w ∈ C, G.Adj w v

def fresh (C : Finset V) (v : V) : Finset V :=
  G.neighborFinset v \ covered G C

/-- Boundary vertices whose entire neighborhood is covered. -/
def dead (C : Finset V) : Finset V :=
  (covered G C \ C).filter fun v => G.neighborFinset v ⊆ covered G C

theorem mem_covered {C : Finset V} {v : V} :
    v ∈ covered G C ↔ v ∈ C ∨ ∃ w ∈ C, G.Adj w v := by simp [covered]

theorem sub_covered (C : Finset V) : C ⊆ covered G C :=
  fun _ h => (mem_covered G).mpr (.inl h)

theorem covered_mono {C D : Finset V} (h : C ⊆ D) : covered G C ⊆ covered G D := by
  intro v hv
  rcases (mem_covered G).mp hv with hv | ⟨w, hw, ha⟩
  · exact sub_covered G D (h hv)
  · exact (mem_covered G).mpr (.inr ⟨w,h hw,ha⟩)

theorem covered_expand {C : Finset V} {x : V} (hx : x ∈ covered G C) :
    covered G (insert x C) = covered G C ∪ fresh G C x := by
  ext v
  simp only [mem_covered, fresh, mem_insert, mem_union, mem_sdiff, G.mem_neighborFinset]
  grind [mem_covered]

theorem fresh_card_zero {C : Finset V} {x : V} (hx : x ∈ C) :
    (fresh G C x).card = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun w hw =>
    (mem_sdiff.mp hw).2 ((mem_covered G).mpr (.inr ⟨x,hx,(G.mem_neighborFinset ..).mp (mem_sdiff.mp hw).1⟩))

theorem dead_subset_expand {C : Finset V} {x : V} (hnt : 0 < (fresh G C x).card) :
    dead G C ⊆ dead G (insert x C) := by
  intro v hv
  obtain ⟨⟨hvb,hvc⟩, hn⟩ := mem_filter.mp hv |>.imp_left mem_sdiff.mp
  have hvx : v ≠ x := by
    intro he
    have hempty : fresh G C x = ∅ := sdiff_eq_empty_iff_subset.mpr (he ▸ hn)
    simp [hempty] at hnt
  have hs := covered_mono G (subset_insert x C)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs hvb, by simp [hvx,hvc]⟩, hn.trans hs⟩

theorem covered_card_expand {C : Finset V} {x : V} (hx : x ∈ covered G C) :
    (covered G (insert x C)).card = (covered G C).card + (fresh G C x).card := by
  rw [covered_expand G hx, card_union_of_disjoint (disjoint_sdiff_self_right)]

omit [Fintype V] [DecidableRel G.Adj] in
theorem connected_insert {C : Finset V} {x y : V}
    (hc : (G.induce (C : Set V)).Connected) (hy : y ∈ C) (hxy : G.Adj x y) :
    (G.induce ((insert x C : Finset V) : Set V)).Connected := by
  have hi : ((insert x C : Finset V) : Set V) = (C : Set V) ∪ {x,y} := by
    ext v
    simp only [Finset.coe_insert, Set.mem_insert_iff, Set.mem_union, Finset.mem_coe,
      Set.mem_singleton_iff]
    aesop
  rw [hi]
  exact SimpleGraph.induce_union_connected hc.preconnected
    (G.induce_pair_connected_of_adj hxy).preconnected ⟨y, hy, by simp⟩

theorem connected_expand {C : Finset V} {x : V}
    (hc : (G.induce (C : Set V)).Connected) (hx : x ∈ covered G C) :
    (G.induce ((insert x C : Finset V) : Set V)).Connected := by
  rcases (mem_covered G).mp hx with h | ⟨y,hy,ha⟩
  · rw [insert_eq_of_mem h]; exact hc
  · exact connected_insert G hc hy ha.symm

theorem terminal_dead {C : Finset V} {v : V} (h : covered G C = univ) :
    v ∈ dead G C ↔ v ∉ C := by
  simp [dead, h]

theorem fresh_dead_of_terminal {C : Finset V} {x : V} (h : covered G (insert x C) = univ) :
    fresh G C x ⊆ dead G (insert x C) := by
  intro v hv
  obtain ⟨hn, hb⟩ := mem_sdiff.mp hv
  apply (terminal_dead G h).mpr
  intro hi
  rcases mem_insert.mp hi with rfl | hi
  · exact (G.notMem_neighborFinset_self _ hn)
  · exact hb (sub_covered G C hi)

theorem dead_gain {C : Finset V} {x : V} {F : Finset V}
    (hp : 0 < (fresh G C x).card) (hF : F ⊆ dead G (insert x C))
    (hdisj : Disjoint (dead G C) F) :
    (dead G C).card + F.card ≤ (dead G (insert x C)).card := by
  rw [← card_union_of_disjoint hdisj]
  exact card_le_card (union_subset (dead_subset_expand G hp) hF)

theorem fresh_singleton {C : Finset V} {x y : V}
    (ha : G.Adj x y) (hy : y ∉ covered G C) (hb : (fresh G C x).card ≤ 1) :
    fresh G C x = {y} := by
  symm
  exact eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ha,hy⟩))
    (by simpa using hb)

theorem fresh_outside_partition (C : Finset V) (y : V) :
    (fresh G C y).card + (G.neighborFinset y ∩ covered G C).card = G.degree y := by
  rw [fresh, ← G.card_neighborFinset_eq_degree]
  exact card_sdiff_add_card_inter _ _

theorem covered_singleton (x : V) : covered G {x} = insert x (G.neighborFinset x) := by
  ext v
  simp [mem_covered, G.mem_neighborFinset]

theorem covered_pair {x y : V} (hxy : G.Adj x y) :
    covered G {x,y} = G.neighborFinset x ∪ G.neighborFinset y := by
  ext v
  simp only [mem_covered, mem_insert, mem_singleton, mem_union, G.mem_neighborFinset]
  constructor
  · rintro ((rfl | rfl) | ⟨w, (rfl | rfl), ha⟩)
    · exact .inr hxy.symm
    · exact .inl hxy
    · exact .inl ha
    · exact .inr ha
  · rintro (h | h)
    · exact .inr ⟨x,.inl rfl,h⟩
    · exact .inr ⟨y,.inr rfl,h⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem singleton_connected (r : V) :
    (G.induce (({r} : Finset V) : Set V)).Connected := by
  let : Nonempty (({r} : Finset V) : Set V) := ⟨⟨r,mem_singleton_self _⟩⟩
  refine ⟨fun u v => ?_⟩
  have he : u = v := Subtype.ext ((mem_singleton.mp u.property).trans (mem_singleton.mp v.property).symm)
  rw [he]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem tree_of_connected_dominating (D : Finset V) (hc : IsConnectedDominating G D)
    [Nontrivial V] : ∃ F : SimpleGraph V, F ≤ G ∧ F.IsTree ∧
      Fintype.card V - D.card ≤ leafCount F := by
  classical
  obtain ⟨r⟩ := hc.1.nonempty
  have witnesses (v : V) (hv : v ∉ D) : ∃ u ∈ D, G.Adj u v := (hc.2 v).resolve_left hv
  let p (v : V) : V := if hv : v ∉ D then (witnesses v hv).choose else r.val
  have hp (v : V) (hv : v ∉ D) : p v ∈ D ∧ G.Adj (p v) v := by
    simpa [p,hv] using (witnesses v hv).choose_spec
  let K : SimpleGraph V := {
    Adj u v := G.Adj u v ∧
      ((u ∈ D ∧ v ∈ D) ∨ (u ∉ D ∧ p u = v) ∨ (v ∉ D ∧ p v = u))
    symm := ⟨fun u v h => ⟨h.1.symm, by tauto⟩⟩
    loopless := ⟨fun v h => h.1.ne rfl⟩ }
  have hKG : K ≤ G := fun _ _ h => h.1
  let lift : G.induce (D : Set V) →g K :=
    ⟨Subtype.val, fun {u v} ha => ⟨ha,.inl ⟨u.property,v.property⟩⟩⟩
  have hreach (v : V) : K.Reachable r.val v := by
    by_cases hv : v ∈ D
    · exact (hc.1 r ⟨v,hv⟩).map lift
    · have h := hp v hv
      exact ((hc.1 r ⟨p v,h.1⟩).map lift).trans
        ((show K.Adj (p v) v from ⟨h.2,.inr (.inr ⟨hv,rfl⟩)⟩).reachable)
  have hK : K.Connected := by
    rw [connected_iff_exists_forall_reachable]
    exact ⟨r.val, hreach⟩
  obtain ⟨F,hFK,hF⟩ := hK.exists_isTree_le
  refine ⟨F,hFK.trans hKG,hF,?_⟩
  have hleaf (v : V) (hv : v ∉ D) : F.degree v = 1 := by
    have huniq (w : V) (h : F.Adj v w) : w = p v := by
      have hk := (hFK h).2
      rcases hk with hh | hh | hh
      · exact (hv hh.1).elim
      · exact hh.2.symm
      · exact (hv (hh.2 ▸ (hp w hh.1).1)).elim
    have hpos := hF.connected.preconnected.degree_pos_of_nontrivial v
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    have ha := (F.mem_neighborFinset ..).mp hw
    exact degree_eq_one_iff_existsUnique_adj.mpr ⟨w,ha,fun u hu => (huniq u hu).trans (huniq w ha).symm⟩
  have hsubset : univ \ D ⊆ univ.filter (fun v => F.degree v = 1) := fun v hv =>
    mem_filter.mpr ⟨mem_univ _, hleaf v (mem_sdiff.mp hv).2⟩
  have hcard := card_le_card hsubset
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hcard
  exact hcard

end ManyLeaves.Literature.KleitmanWest
