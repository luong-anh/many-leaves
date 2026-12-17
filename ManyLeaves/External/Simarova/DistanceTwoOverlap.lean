module

public import ManyLeaves.External.Simarova.OverlapCounting
public import ManyLeaves.External.Simarova.OverlapCompletion

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (touching touching_partition mem_touching mem_fresh
  touching_disjoint_dead dead_of_fresh_subset)

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Simarova, Lemma 5. The three neighbors of the second vertex outside
the boundary vertex and its triangle form a clique. -/
theorem distance_two_extra_clique {C : Finset V} (hd : ∀ v, 6 ≤ G.degree v)
    (hn : ¬ Progress G C) {r a b : V} (hr : r ∈ covered G C)
    (ha : a ∈ fresh G C r) (hab : G.Adj a b) (hb : (touching G C b).card = 0) :
    ((fresh G C b \ insert a (fresh G C a) : Finset V) : Set V).Pairwise G.Adj := by
  let A := fresh G C a
  let Q := insert a A
  let U := insert b (fresh G C b)
  let P := fresh G C b \ Q
  let E := insert b (insert a (insert r C))
  have hbA : b ∈ A :=
    (mem_fresh G).mpr ⟨hab, no_contact_outside G ((mem_fresh G).mp ha).2 hab hb⟩
  obtain ⟨hdb, hex, hcore, hcov, hsub⟩ := distance_two_constraints G hd hn hr ha hab hb
  obtain ⟨hthree, _, _, htriangle, hclique, houtside⟩ :=
    distance_two_triangle G hd hn hr ha hab hb
  have hPcard : P.card = 3 := (distance_two_extra_counts G hd hn hr ha hab hb).2.1 b hbA
  have hrT := (mem_touching G).mpr ⟨((mem_fresh G).mp ha).1.symm, hr⟩
  have hp (v : V) (hv : v ∈ P) : v ∉ Q ∧ v ∈ fresh G C b :=
    (mem_sdiff.mp hv).symm
  have hvout (v : V) (hv : v ∈ U) : v ∉ covered G C := by
    rcases mem_insert.mp hv with h | h
    · exact h ▸ ((mem_fresh G).mp hbA).2
    · exact ((mem_fresh G).mp h).2
  have hQU : Q ⊆ U := insert_subset_iff.mpr ⟨
    mem_insert_of_mem ((mem_fresh G).mpr ⟨hab.symm, ((mem_fresh G).mp ha).2⟩),
    subset_union_right.trans hsub⟩
  have hUcard : U.card = 7 := by
    have := touching_partition G C b
    change (insert b (fresh G C b)).card = _
    rw [card_insert_of_notMem (fun h => ((mem_fresh G).mp h).1.ne rfl)]
    omega
  have hUa : U = Q ∪ P := by
    have hbQ : b ∈ Q := mem_insert_of_mem hbA
    have he : U \ Q = P := by
      ext v
      simp only [U, P, mem_insert, mem_sdiff]
      grind
    rw [← he, union_sdiff_of_subset hQU]
  have hstart (x : V) (hx : x ∈ P) : x ≠ a ∧ x ∉ A :=
    not_or.mp (fun h => (hp x hx).1 (mem_insert.mpr h))
  have hcollapse (x y : V) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
      (w : V) (hw : w ∈ A) : G.Adj x w := by
    by_contra hnw
    let M : Finset V := {x, y, a, w}
    have hM : M ⊆ U := by
      simp only [M, insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_insert_of_mem (hp x hx).2, mem_insert_of_mem (hp y hy).2,
        hQU (mem_insert_self _ _), hQU (mem_insert_of_mem hw)⟩
    have hMcard : M.card = 4 := by
      have ⟨hxa, hxA⟩ := hstart x hx
      have ⟨hya, hyA⟩ := hstart y hy
      have haw : a ≠ w := ((mem_fresh G).mp hw).1.ne
      simp [M, hxy, hxa, hya, show x ≠ w from fun e => hxA (e ▸ hw),
        show y ≠ w from fun e => hyA (e ▸ hw), haw, card_insert_of_notMem]
    obtain ⟨hz, hmax⟩ := houtside x (hp x hx).2 (hstart x hx).1
    have hnxA : ¬ G.Adj x a := fun h =>
      (hstart x hx).2 ((mem_fresh G).mpr ⟨h.symm, ((mem_fresh G).mp (hp x hx).2).2⟩)
    have htouch : touching G E x ⊆ U \ M := by
      intro z hzT
      obtain ⟨hxz, hzE⟩ := (mem_touching G).mp hzT
      change z ∈ covered G E at hzE
      rw [show covered G E = covered G C ∪ U from hcov, mem_union] at hzE
      have hzU := hzE.resolve_left (fun hzC => notMem_empty z
        (card_eq_zero.mp hz ▸ (mem_touching G).mpr ⟨hxz, hzC⟩))
      have hnot : z ∉ M := by
        simp only [M, mem_insert, mem_singleton]
        rintro (rfl | rfl | rfl | rfl)
        · exact hxz.ne rfl
        · exact hnxy hxz
        · exact hnxA hxz
        · exact hnw hxz
      exact mem_sdiff.mpr ⟨hzU, hnot⟩
    have hcard := card_le_card htouch
    rw [card_sdiff_of_subset hM, hUcard, hMcard] at hcard
    have := hd x
    have := touching_partition G E x
    change (fresh G E x).card ≤ 2 at hmax
    omega
  intro x hx y hy hxy
  change x ∈ P at hx
  change y ∈ P at hy
  by_contra hnxy
  have hy' : y ∈ P.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((P.erase x).erase y).card by
    rw [card_erase_of_mem hy', card_erase_of_mem hx, hPcard]
    decide)
  obtain ⟨hzy, hzx, hzP⟩ := (mem_erase.mp hz).imp_right mem_erase.mp
  have hP : P = {x, y, z} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨hx, insert_subset_iff.mpr ⟨hy, singleton_subset_iff.mpr hzP⟩⟩) ?_
    rw [hPcard]
    simp [hxy, hzx.symm, hzy.symm, card_insert_of_notMem]
  obtain ⟨w, hwA, hwb, hzw⟩ :=
    distance_two_common_neighbor G hd hn hr ha hab hb (hp z hzP).2 (hstart z hzP).1
  have hwU := hQU (mem_insert_of_mem hwA)
  have hwN : U.erase w ⊆ G.neighborFinset w := by
    intro v hv
    obtain ⟨hvw, hvU⟩ := mem_erase.mp hv
    rw [hUa, mem_union] at hvU
    apply (G.mem_neighborFinset ..).mpr
    rcases hvU with hvQ | hvP
    · rcases mem_insert.mp hvQ with h | h
      · exact h ▸ ((mem_fresh G).mp hwA).1.symm
      · exact hclique hwA h hvw.symm
    · rw [hP] at hvP
      simp only [mem_insert, mem_singleton] at hvP
      rcases hvP with h | h | h
      · exact h.symm ▸ (hcollapse x y hx hy hxy hnxy w hwA).symm
      · exact h.symm ▸ (hcollapse y x hy hx hxy.symm (fun h => hnxy h.symm) w hwA).symm
      · exact h.symm ▸ hzw.symm
  have hwEq : U.erase w = G.neighborFinset w := by
    refine eq_of_subset_of_card_le hwN ?_
    rw [G.card_neighborFinset_eq_degree, card_erase_of_mem hwU, hUcard, (htriangle w hwA).2]
  have hwEC : w ∈ covered G E := by rw [hcov]; exact mem_union_right _ hwU
  have hwdead : w ∈ dead G E := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwEC, ?_⟩, ?_⟩
    · have hwa : w ≠ a := ((mem_fresh G).mp hwA).1.ne.symm
      have hwout := ((mem_fresh G).mp hwA).2
      simp only [E, mem_insert, not_or]
      exact ⟨hwb, hwa, fun h => hwout (h ▸ hr), fun h => hwout (sub_covered G C h)⟩
    · rw [← hwEq, hcov]
      exact (erase_subset _ _).trans subset_union_right
  let M := insert w ((touching G C a).erase r)
  have hMsubset : M ⊆ dead G E := insert_subset_iff.mpr
    ⟨hwdead, distance_two_old_dead G hd hn hr ha hab hb⟩
  have hMcard : M.card = 3 := by
    have hwt : w ∉ (touching G C a).erase r := fun h =>
      ((mem_fresh G).mp hwA).2 ((mem_touching G).mp (mem_of_mem_erase h)).2
    change (insert w ((touching G C a).erase r)).card = _
    rw [card_insert_of_notMem hwt, card_erase_of_mem hrT, hthree]
  have hMdisj : Disjoint (dead G C) M := by
    rw [Finset.disjoint_left]
    intro v hv hvM
    rcases mem_insert.mp hvM with rfl | h
    · exact ((mem_fresh G).mp hwA).2 (mem_sdiff.mp (mem_filter.mp hv).1).1
    · exact Finset.disjoint_left.mp (touching_disjoint_dead G ((mem_fresh G).mp ha).2)
        hv (mem_of_mem_erase h)
  have hDcount := hex.dead_count hMsubset hMdisj
  have hcovcard : (covered G E).card = (covered G C).card + 7 := by
    rw [hcov, card_union_of_disjoint (Finset.disjoint_left.mpr (fun v hv hvU => hvout v hvU hv)),
      hUcard]
  exact hn (progress_of_counts G hex (n := 7) (k := 3) (m := 3)
    (by decide) hcovcard.ge hcore (hMcard ▸ hDcount) (by decide))

/-- The overlapping extra-neighbor triples exhaust the stalled distance-two cases. -/
theorem distance_two_progress {C : Finset V} (hd : ∀ v, 6 ≤ G.degree v)
    {r a b : V} (hr : r ∈ covered G C) (ha : a ∈ fresh G C r)
    (hab : G.Adj a b) (hb : (touching G C b).card = 0) : Progress G C := by
  by_contra hn
  obtain ⟨hA, hP, hfreq⟩ := distance_two_extra_counts G hd hn hr ha hab hb
  obtain ⟨hlo, hhi, hall⟩ := extra_triple_union hA hP hfreq
  obtain ⟨_, _, _, hdegree, _, _⟩ := distance_two_triangle G hd hn hr ha hab hb
  have hclique := extra_triple_clique G hA hfreq (fun t ht =>
    distance_two_extra_clique G hd hn hr ha ((mem_fresh G).mp ht).1 (hdegree t ht).1)
  refine hn (overlap_completion G hd hr ha hab hb hlo hhi hP ?_ hclique)
  intro h
  obtain ⟨f, hf, hft⟩ := hall h
  exact ⟨f, hf, fun t ht => (G.mem_neighborFinset ..).mpr
    ((mem_fresh G).mp (mem_sdiff.mp (hft t ht)).1).1.symm⟩

end ManyLeaves.Literature.Simarova
