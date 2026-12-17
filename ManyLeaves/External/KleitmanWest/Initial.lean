module

public import ManyLeaves.External.KleitmanWest.Bounds

public section
open Finset SimpleGraph
namespace ManyLeaves.Literature.KleitmanWest

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem neighborFinset_eq_triple (hdeg : ∀ v, G.degree v = 3) {v a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) :
    G.neighborFinset v = {a,b,c} := by
  symm
  apply eq_of_subset_of_card_le
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact (G.mem_neighborFinset ..).mpr ha
    · exact (G.mem_neighborFinset ..).mpr hb
    · exact (G.mem_neighborFinset ..).mpr hc
  · simp [hab,hac,hbc,hdeg]

/-- Initialization in Kleitman–West Theorem 2. In the cubic case one can
start on an edge in no triangle, unless the graph is the complete graph on four vertices. -/
theorem cubic_init (hc : G.Connected) (hdeg : ∀ v, G.degree v = 3) :
    (∃ x y, G.Adj x y ∧ ∀ z, G.Adj x z → ¬ G.Adj y z) ∨
      (Fintype.card V = 4 ∧ G = ⊤) := by
  classical
  by_cases hedges : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z
  · right
    obtain ⟨r⟩ := hc.nonempty
    obtain ⟨a,b,c,hab,hac,hbc,hn⟩ := card_eq_three.mp (by
      rw [G.card_neighborFinset_eq_degree, hdeg] : (G.neighborFinset r).card = 3)
    have mr (v : V) : G.Adj r v ↔ v = a ∨ v = b ∨ v = c := by
      rw [← G.mem_neighborFinset, hn]
      simp
    have near (v : V) (hv : G.Adj r v) : ∃ w, G.Adj r w ∧ G.Adj v w := hedges r v hv
    have ha := near a ((mr _).mpr (.inl rfl))
    have hb := near b ((mr _).mpr (.inr (.inl rfl)))
    have hcc := near c ((mr _).mpr (.inr (.inr rfl)))
    obtain ⟨x,y,z, hxy,hxz,hyz, hrx,hry,hrz, hnx, hyx,hzx⟩ :
        ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
          G.Adj r x ∧ G.Adj r y ∧ G.Adj r z ∧
          G.neighborFinset r = {x,y,z} ∧ G.Adj y x ∧ G.Adj z x := by
      have h1 : G.Adj a b ∨ G.Adj a c := by
        obtain ⟨w, hwr, hwa⟩ := ha
        rcases (mr w).mp hwr with rfl | rfl | rfl
        · exact (hwa.ne rfl).elim
        · exact .inl hwa
        · exact .inr hwa
      have h2 : G.Adj b a ∨ G.Adj b c := by
        obtain ⟨w, hwr, hwb⟩ := hb
        rcases (mr w).mp hwr with rfl | rfl | rfl
        · exact .inl hwb
        · exact (hwb.ne rfl).elim
        · exact .inr hwb
      have h3 : G.Adj c a ∨ G.Adj c b := by
        obtain ⟨w, hwr, hwc⟩ := hcc
        rcases (mr w).mp hwr with rfl | rfl | rfl
        · exact .inl hwc
        · exact .inr hwc
        · exact (hwc.ne rfl).elim
      have hA : G.Adj r a := (mr _).mpr (.inl rfl)
      have hB : G.Adj r b := (mr _).mpr (.inr (.inl rfl))
      have hC : G.Adj r c := (mr _).mpr (.inr (.inr rfl))
      by_cases hAB : G.Adj a b
      · by_cases hAC : G.Adj a c
        · exact ⟨a,b,c,hab,hac,hbc,hA,hB,hC, hn,hAB.symm,hAC.symm⟩
        · have hCB := h3.resolve_left (fun h => hAC h.symm)
          exact ⟨b,a,c,hab.symm,hbc,hac,hB,hA,hC,
            neighborFinset_eq_triple G hdeg hab.symm hbc hac hB hA hC,hAB,hCB⟩
      · have hAC := h1.resolve_left hAB
        have hBC := h2.resolve_left (fun h => hAB h.symm)
        exact ⟨c,a,b,hac.symm,hbc.symm,hab,hC,hA,hB,
          neighborFinset_eq_triple G hdeg hac.symm hbc.symm hab hC hA hB,hAC,hBC⟩
    have hnX := neighborFinset_eq_triple G hdeg hry.ne hrz.ne hyz hrx.symm hyx.symm hzx.symm
    have hYZ : G.Adj y z := by
      by_contra hno
      have hmore : 2 < (G.neighborFinset y).card := by simp [hdeg]
      have hpair : ({r,x} : Finset V).card = 2 := by simp [hrx.ne]
      have hlt : ({r,x} : Finset V).card < (G.neighborFinset y).card := by rwa [hpair]
      obtain ⟨w, hw, hnrx⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hwr : w ≠ r := fun h => hnrx (by simp [h])
      have hwx : w ≠ x := fun h => hnrx (by simp [h])
      have hyw := (G.mem_neighborFinset _ _).mp hw
      have hwz : w ≠ z := fun hm => hno (hm ▸ hyw)
      have hnY := neighborFinset_eq_triple G hdeg hrx.ne hwr.symm hwx.symm hry.symm hyx hyw
      obtain ⟨u, hyu, hwu⟩ := hedges y w hyw
      have hu := (G.mem_neighborFinset _ _).mpr hyu
      rw [hnY] at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · have hwN := (G.mem_neighborFinset _ _).mpr hwu.symm
        rw [hnx] at hwN
        simp only [mem_insert, mem_singleton] at hwN
        exact hwN.elim hwx (fun hwN => hwN.elim hyw.ne.symm hwz)
      · have hwN := (G.mem_neighborFinset _ _).mpr hwu.symm
        rw [hnX] at hwN
        simp only [mem_insert, mem_singleton] at hwN
        exact hwN.elim hwr (fun hwN => hwN.elim hyw.ne.symm hwz)
      · exact hwu.ne rfl
    have hnY := neighborFinset_eq_triple G hdeg hrx.ne hrz.ne hxz hry.symm hyx hYZ
    have hnZ := neighborFinset_eq_triple G hdeg hrx.ne hry.ne hxy hrz.symm hzx hYZ.symm
    let S : Finset V := {r,x,y,z}
    have hclosed {u v : V} (hu : u ∈ S) (ha : G.Adj u v) : v ∈ S := by
      have hv := (G.mem_neighborFinset _ _).mpr ha
      simp only [S, mem_insert, mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;>
        simp only [hnx, hnX, hnY, hnZ, mem_insert, mem_singleton] at hv <;> tauto
    have mem_walk {u v : V} (p : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
      induction p with
      | nil => exact hu
      | cons ha _ ih => exact ih (hclosed hu ha)
    have hS : S = univ := by
      ext v
      obtain ⟨p⟩ := hc r v
      exact ⟨fun _ => mem_univ _, fun _ => mem_walk p (mem_insert_self ..)⟩
    have h4 : S.card = 4 := by simp [S,hrx.ne,hry.ne,hrz.ne,hxy,hxz,hyz]
    refine ⟨by simpa [hS] using h4, ?_⟩
    ext u v
    have hu : u ∈ S := hS ▸ mem_univ _
    have hv : v ∈ S := hS ▸ mem_univ _
    simp only [S, mem_insert, mem_singleton] at hu hv
    rw [top_adj]
    constructor
    · exact Adj.ne
    · intro hne
      rcases hu with rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl <;>
        first | contradiction | assumption | exact hrx.symm | exact hry.symm |
          exact hrz.symm | exact hyx.symm | exact hzx.symm | exact hYZ.symm
  · left
    push Not at hedges
    exact hedges

end ManyLeaves.Literature.KleitmanWest
