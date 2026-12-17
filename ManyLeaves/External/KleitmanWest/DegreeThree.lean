module

public import ManyLeaves.External.KleitmanWest.Initial
public import ManyLeaves.External.Domination
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.Linarith

public section
open Finset SimpleGraph

namespace ManyLeaves.Literature.KleitmanWest

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices covered by the expanded vertices of the partial tree. -/
private def covered (C : Finset V) : Finset V :=
  C ∪ univ.filter fun v => ∃ w ∈ C, G.Adj w v

private def fresh (C : Finset V) (v : V) : Finset V :=
  G.neighborFinset v \ covered G C

/-- Boundary vertices whose entire neighborhood is covered. -/
private def dead (C : Finset V) : Finset V :=
  (covered G C \ C).filter fun v => G.neighborFinset v ⊆ covered G C

private theorem mem_covered {C : Finset V} {v : V} :
    v ∈ covered G C ↔ v ∈ C ∨ ∃ w ∈ C, G.Adj w v := by simp [covered]

private theorem sub_covered (C : Finset V) : C ⊆ covered G C :=
  fun _ h => (mem_covered G).mpr (.inl h)

private theorem covered_mono {C D : Finset V} (h : C ⊆ D) : covered G C ⊆ covered G D := by
  intro v hv
  rcases (mem_covered G).mp hv with hv | ⟨w, hw, ha⟩
  · exact sub_covered G D (h hv)
  · exact (mem_covered G).mpr (.inr ⟨w,h hw,ha⟩)

private theorem covered_expand {C : Finset V} {x : V} (hx : x ∈ covered G C) :
    covered G (insert x C) = covered G C ∪ fresh G C x := by
  ext v
  simp only [mem_covered, fresh, mem_insert, mem_union, mem_sdiff, G.mem_neighborFinset]
  grind [mem_covered]

private theorem fresh_card_zero {C : Finset V} {x : V} (hx : x ∈ C) :
    (fresh G C x).card = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun w hw =>
    (mem_sdiff.mp hw).2 ((mem_covered G).mpr (.inr ⟨x,hx,(G.mem_neighborFinset ..).mp (mem_sdiff.mp hw).1⟩))

private theorem dead_subset_expand {C : Finset V} {x : V} (hnt : 0 < (fresh G C x).card) :
    dead G C ⊆ dead G (insert x C) := by
  intro v hv
  obtain ⟨⟨hvb,hvc⟩, hn⟩ := mem_filter.mp hv |>.imp_left mem_sdiff.mp
  have hvx : v ≠ x := by
    intro he
    have hempty : fresh G C x = ∅ := sdiff_eq_empty_iff_subset.mpr (he ▸ hn)
    simp [hempty] at hnt
  have hs := covered_mono G (subset_insert x C)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs hvb, by simp [hvx,hvc]⟩, hn.trans hs⟩

private theorem covered_card_expand {C : Finset V} {x : V} (hx : x ∈ covered G C) :
    (covered G (insert x C)).card = (covered G C).card + (fresh G C x).card := by
  rw [covered_expand G hx, card_union_of_disjoint (disjoint_sdiff_self_right)]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem connected_insert {C : Finset V} {x y : V}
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

private theorem connected_expand {C : Finset V} {x : V}
    (hc : (G.induce (C : Set V)).Connected) (hx : x ∈ covered G C) :
    (G.induce ((insert x C : Finset V) : Set V)).Connected := by
  rcases (mem_covered G).mp hx with h | ⟨y,hy,ha⟩
  · rw [insert_eq_of_mem h]; exact hc
  · exact connected_insert G hc hy ha.symm

private def credit (C : Finset V) : ℤ :=
  2 * (covered G C).card + (dead G C).card - 3 * C.card

private theorem credit_difference {C : Finset V} {x : V} (hx : x ∈ covered G C)
    (hg : 0 < (fresh G C x).card) :
    credit G (insert x C) =
      credit G C + 2 * (fresh G C x).card - 3 +
        ((dead G (insert x C)).card : ℤ) - (dead G C).card := by
  have hxc : x ∉ C := fun h => Nat.not_lt_zero _ (fresh_card_zero G h ▸ hg)
  simp only [credit, covered_card_expand G hx, card_insert_of_notMem hxc, Nat.cast_add, Nat.cast_one]
  omega

private theorem terminal_dead {C : Finset V} {v : V} (h : covered G C = univ) :
    v ∈ dead G C ↔ v ∉ C := by
  simp [dead, h]

private theorem fresh_dead_of_terminal {C : Finset V} {x : V} (h : covered G (insert x C) = univ) :
    fresh G C x ⊆ dead G (insert x C) := by
  intro v hv
  obtain ⟨hn, hb⟩ := mem_sdiff.mp hv
  apply (terminal_dead G h).mpr
  intro hi
  rcases mem_insert.mp hi with rfl | hi
  · exact (G.notMem_neighborFinset_self _ hn)
  · exact hb (sub_covered G C hi)

private theorem dead_gain {C : Finset V} {x : V} {F : Finset V}
    (hp : 0 < (fresh G C x).card) (hF : F ⊆ dead G (insert x C))
    (hdisj : Disjoint (dead G C) F) :
    (dead G C).card + F.card ≤ (dead G (insert x C)).card := by
  rw [← card_union_of_disjoint hdisj]
  exact card_le_card (union_subset (dead_subset_expand G hp) hF)

private theorem expand_credit {C : Finset V} {x : V} (hx : x ∈ covered G C)
    (hp : 0 < (fresh G C x).card) :
    credit G C + 2 * ((fresh G C x).card : ℤ) - 3 ≤ credit G (insert x C) := by
  have h := card_le_card (dead_subset_expand G hp)
  rw [credit_difference G hx hp]
  omega

private theorem expand_terminal_credit {C : Finset V} {x : V} (hx : x ∈ covered G C)
    (hp : 0 < (fresh G C x).card) (h : covered G (insert x C) = univ) :
    credit G C + 3 * ((fresh G C x).card : ℤ) - 3 ≤ credit G (insert x C) := by
  have hd : Disjoint (dead G C) (fresh G C x) := by
    apply Finset.disjoint_left.mpr
    intro w hw hf
    exact (mem_sdiff.mp hf).2 (mem_sdiff.mp (mem_filter.mp hw).1).1
  have hcard := dead_gain G hp (fresh_dead_of_terminal G h) hd
  rw [credit_difference G hx hp]
  omega

private theorem fresh_singleton {C : Finset V} {x y : V}
    (ha : G.Adj x y) (hy : y ∉ covered G C) (hb : (fresh G C x).card ≤ 1) :
    fresh G C x = {y} := by
  symm
  exact eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ha,hy⟩))
    (by simpa using hb)

private theorem fresh_outside_partition (C : Finset V) (y : V) :
    (fresh G C y).card + (G.neighborFinset y ∩ covered G C).card = G.degree y := by
  rw [fresh, ← G.card_neighborFinset_eq_degree]
  exact card_sdiff_add_card_inter _ _

private theorem cubic_O2 {C : Finset V} {x y : V}
    (hx : x ∈ covered G C) (hxy : G.Adj x y) (hy : y ∉ covered G C)
    (hsmall : ∀ v ∈ covered G C, (fresh G C v).card ≤ 1)
    (hinside : 2 ≤ (G.neighborFinset y ∩ covered G C).card)
    (hydeg : 3 ≤ G.degree y) :
    credit G C ≤ credit G (insert x C) ∧
      (covered G (insert x C) = univ → credit G C + 2 ≤ credit G (insert x C)) := by
  let A := G.neighborFinset y ∩ covered G C
  have hs := fresh_singleton G hxy hy (hsmall x hx)
  have hp : 0 < (fresh G C x).card := by simp [hs]
  have hxb : x ∈ A := mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hxy.symm,hx⟩
  have hnew : covered G (insert x C) = insert y (covered G C) := by
    rw [covered_expand G hx, hs, union_singleton]
  have hadj (v : V) (hv : v ∈ A) : G.Adj v y :=
    ((G.mem_neighborFinset ..).mp (mem_inter.mp hv).1).symm
  have hdead : A.erase x ⊆ dead G (insert x C) := by
    intro v hv
    obtain ⟨hvx,hvA⟩ := mem_erase.mp hv
    have hvB := (mem_inter.mp hvA).2
    have hf := fresh_singleton G (hadj _ hvA) hy (hsmall _ hvB)
    have hvc : v ∉ C := fun hm =>
      (show (fresh G C v).card ≠ 0 by simp [hf]) (fresh_card_zero G hm)
    rw [dead, hnew]
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hvB, by simp [hvx,hvc]⟩, ?_⟩
    intro w hw
    by_cases hwB : w ∈ covered G C
    · exact mem_insert_of_mem hwB
    · have hfw : w ∈ fresh G C v := mem_sdiff.mpr ⟨hw,hwB⟩
      rw [hf, mem_singleton] at hfw
      exact hfw ▸ mem_insert_self ..
  have hold : Disjoint (dead G C) A := by
    apply Finset.disjoint_left.mpr
    intro w hw hwa
    exact hy ((mem_filter.mp hw).2 ((G.mem_neighborFinset ..).mpr (hadj _ hwa)))
  have gain := dead_gain G hp hdead (hold.mono_right (erase_subset ..))
  rw [card_erase_of_mem hxb] at gain
  rw [credit_difference G hx hp, hs, card_singleton]
  change 2 ≤ A.card at hinside
  constructor
  · omega
  · intro hterm
    have hY : y ∈ dead G (insert x C) := by
      have h := fresh_dead_of_terminal G hterm (x := x)
      rw [hs] at h
      exact h (mem_singleton_self _)
    have hAcard : A.card = G.degree y := by
      unfold A
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      apply inter_eq_left.mpr
      intro w hw
      have hin : w ∈ insert y (covered G C) := by rw [← hnew, hterm]; exact mem_univ _
      exact (mem_insert.mp hin).resolve_left (fun h => G.notMem_neighborFinset_self y (h ▸ hw))
    have hyA : y ∉ A := fun h => G.notMem_neighborFinset_self _ (mem_inter.mp h).1
    have hdisj : Disjoint (dead G C) (insert y (A.erase x)) := by
      apply Finset.disjoint_left.mpr
      intro v hv hh
      rcases mem_insert.mp hh with rfl | hh
      · exact hy (mem_sdiff.mp (mem_filter.mp hv).1).1
      · exact Finset.disjoint_left.mp hold hv (erase_subset _ _ hh)
    have hfull := dead_gain G hp (insert_subset hY hdead) hdisj
    rw [card_insert_of_notMem (fun hh => hyA (erase_subset _ _ hh)), card_erase_of_mem hxb] at hfull
    omega

private theorem cubic_step (hc : G.Connected) (hd : ∀ v, 3 ≤ G.degree v) {C : Finset V}
    (hC : (G.induce (C : Set V)).Connected) (hproper : covered G C ≠ univ) :
    ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧ C.card < D.card ∧
      credit G C ≤ credit G D ∧ (covered G D = univ → credit G C + 2 ≤ credit G D) := by
  by_cases hbig : ∃ x ∈ covered G C, 2 ≤ (fresh G C x).card
  · obtain ⟨x,hx,hg⟩ := hbig
    have hp : 0 < (fresh G C x).card := by omega
    have hxC : x ∉ C := fun h => Nat.not_lt_zero _ (fresh_card_zero G h ▸ hp)
    refine ⟨insert x C, connected_expand G hC hx, by simp [card_insert_of_notMem hxC], ?_, ?_⟩
    · have h := expand_credit G hx hp
      omega
    · intro h
      have he := expand_terminal_credit G hx hp h
      omega
  · have hsmall (x : V) (hx : x ∈ covered G C) : (fresh G C x).card ≤ 1 := by
      by_contra! h
      exact hbig ⟨x,hx,by omega⟩
    obtain ⟨r⟩ := hC.nonempty
    have hr : r.val ∈ covered G C := sub_covered G C r.property
    obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card
      (card_lt_card (ssubset_of_subset_of_ne (subset_univ _) hproper))
    obtain ⟨p⟩ := hc r.val w
    obtain ⟨e,-,hx,hy⟩ := p.exists_boundary_dart (covered G C : Set V) hr hw
    let x := e.fst
    let y := e.snd
    have hxy : G.Adj x y := e.adj
    have hs := fresh_singleton G hxy hy (hsmall x hx)
    have hp : 0 < (fresh G C x).card := by simp [hs]
    have hxC : x ∉ C := fun h => Nat.not_lt_zero _ (fresh_card_zero G h ▸ hp)
    have hc₁ := connected_expand G hC hx
    by_cases hA : 2 ≤ (G.neighborFinset y ∩ covered G C).card
    · obtain ⟨h0,h1⟩ := cubic_O2 G hx hxy hy hsmall hA (hd y)
      exact ⟨insert x C, hc₁, by simp [card_insert_of_notMem hxC], h0, h1⟩
    · let C' := insert x C
      have hnew : covered G C' = insert y (covered G C) := by
        rw [covered_expand G hx, hs, union_singleton]
      have hy' : y ∈ covered G C' := hnew.symm ▸ mem_insert_self ..
      have hsame : fresh G C' y = fresh G C y := by
        unfold fresh
        rw [hnew]
        ext v
        simp only [mem_sdiff, mem_insert, not_or]
        exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h =>
          ⟨h.1, fun he => G.notMem_neighborFinset_self y (he ▸ h.1), h.2⟩⟩
      have hgy : 2 ≤ (fresh G C' y).card := by
        rw [hsame]
        have h := fresh_outside_partition G C y
        have hm := hd y
        omega
      have hp' : 0 < (fresh G C' y).card := by omega
      have hyC' : y ∉ C' := fun h => Nat.not_lt_zero _ (fresh_card_zero G h ▸ hp')
      have hCx := expand_credit G hx hp
      rw [hs, card_singleton, Nat.cast_one] at hCx
      change credit G C + 2 * 1 - 3 ≤ credit G C' at hCx
      have hcy := expand_credit G hy' hp'
      refine ⟨insert y C', connected_expand G hc₁ hy', ?_, ?_, ?_⟩
      · simp [C', card_insert_of_notMem hyC', card_insert_of_notMem hxC]
      · omega
      · intro h
        have hpT := expand_terminal_credit G hy' hp' h
        omega

private theorem grow_to_cover (hc : G.Connected) (hd : ∀ v, 3 ≤ G.degree v)
    (C : Finset V) (hC : (G.induce (C : Set V)).Connected)
    (hb : 6 ≤ credit G C) (hf : covered G C = univ → 8 ≤ credit G C) :
    ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧ covered G D = univ ∧ 8 ≤ credit G D := by
  induction C using (measure (fun C : Finset V => Fintype.card V - C.card)).wf.induction with
  | h C ih =>
    by_cases h : covered G C = univ
    · exact ⟨C,hC,h,hf h⟩
    · obtain ⟨D,hD,hcard,hgain,hend⟩ := cubic_step G hc hd hC h
      have hle := card_le_univ D
      exact ih D (by change Fintype.card V - D.card < Fintype.card V - C.card; omega)
        hD (hb.trans hgain) (fun he => by have := hend he; omega)

private theorem covered_singleton (x : V) : covered G {x} = insert x (G.neighborFinset x) := by
  ext v
  simp [mem_covered, G.mem_neighborFinset]

private theorem covered_pair {x y : V} (hxy : G.Adj x y) :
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

private theorem terminal_credit {C : Finset V} (h : covered G C = univ) :
    credit G C = 3 * (Fintype.card V : ℤ) - 4 * C.card := by
  have hd : dead G C = univ \ C := by
    ext v
    simp [terminal_dead G h]
  simp only [credit, h, card_univ, hd, card_sdiff_of_subset (subset_univ C),
    Nat.cast_sub (card_le_univ C)]
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem singleton_connected (r : V) :
    (G.induce (({r} : Finset V) : Set V)).Connected := by
  let : Nonempty (({r} : Finset V) : Set V) := ⟨⟨r,mem_singleton_self _⟩⟩
  refine ⟨fun u v => ?_⟩
  have he : u = v := Subtype.ext ((mem_singleton.mp u.property).trans (mem_singleton.mp v.property).symm)
  rw [he]

private theorem cubic_seed (hc : G.Connected) (hd : ∀ v, 3 ≤ G.degree v) :
    ∃ C : Finset V, (G.induce (C : Set V)).Connected ∧ 6 ≤ credit G C ∧
      (covered G C = univ → 8 ≤ credit G C) := by
  by_cases hbig : ∃ r, 4 ≤ G.degree r
  · obtain ⟨r,hdeg⟩ := hbig
    have hb : (covered G {r}).card = G.degree r + 1 := by
      rw [covered_singleton G r, card_insert_of_notMem (G.notMem_neighborFinset_self r),
        G.card_neighborFinset_eq_degree]
    refine ⟨{r}, singleton_connected G r, ?_, ?_⟩
    · simp only [credit, hb, card_singleton, Nat.cast_add, Nat.cast_one]
      omega
    · intro he
      rw [terminal_credit G he, card_singleton]
      rw [he, card_univ] at hb
      omega
  · have hdeg (v : V) : G.degree v = 3 := le_antisymm
      (Nat.lt_succ_iff.mp (not_le.mp fun h => hbig ⟨v,h⟩)) (hd v)
    rcases cubic_init G hc hdeg with ⟨x,y,hxy,hfree⟩ | ⟨hn,hG⟩
    · have hb : (covered G {x,y}).card = 6 := by
        rw [covered_pair G hxy, card_union_of_disjoint, G.card_neighborFinset_eq_degree,
          G.card_neighborFinset_eq_degree, hdeg, hdeg]
        exact Finset.disjoint_left.mpr fun w hx hy =>
          hfree w ((G.mem_neighborFinset ..).mp hx) ((G.mem_neighborFinset ..).mp hy)
      have h2 : ({x,y} : Finset V).card = 2 := by simp [hxy.ne]
      have hconn : (G.induce (({x,y} : Finset V) : Set V)).Connected := by
        rw [Finset.coe_insert, Finset.coe_singleton]
        exact G.induce_pair_connected_of_adj hxy
      refine ⟨{x,y}, hconn, ?_, ?_⟩
      · simp only [credit,hb,h2,Nat.cast_ofNat]
        omega
      · intro he
        rw [terminal_credit G he,h2]
        rw [he,card_univ] at hb
        omega
    · obtain ⟨r⟩ := hc.nonempty
      have he : covered G {r} = univ := by
        rw [covered_singleton]
        ext v
        simp [G.mem_neighborFinset,hG,eq_comm,em]
      have hcredit : credit G {r} = 8 := by rw [terminal_credit G he,card_singleton,hn]; norm_num
      exact ⟨{r},singleton_connected G r, by rw [hcredit]; decide, fun _ => hcredit.ge⟩

/-- A connected dominating set of the size guaranteed by Kleitman–West's
three expansion rules and the terminal dead-leaf count. -/
theorem degreeThree_domination (hc : G.Connected) (hd : ∀ v, 3 ≤ G.degree v) :
    ∃ D : Finset V, IsConnectedDominating G D ∧ 8 + 4 * D.card ≤ 3 * Fintype.card V := by
  obtain ⟨C,hC,hb,hf⟩ := cubic_seed G hc hd
  obtain ⟨D,hD,he,hw⟩ := grow_to_cover G hc hd C hC hb hf
  refine ⟨D, ⟨hD, ?_⟩, ?_⟩
  · intro v
    exact (mem_covered G).mp (he.symm ▸ mem_univ v)
  · rw [terminal_credit G he] at hw
    omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem tree_of_connected_dominating (D : Finset V) (hc : IsConnectedDominating G D)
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

/-- **Kleitman–West, Theorem 2** (`ext:kw3`). Use their three expansion rules,
the potential `3·leaves + dead − order`, and the extra credit at the final
operation. The connected core represents the vertices already expanded. -/
theorem degreeThree (V : Type*) [Fintype V] : DegreeThreeBound V := by
  classical
  intro G _ hc hd
  obtain ⟨r⟩ := hc.nonempty
  have h4 : 4 ≤ Fintype.card V := (hd r).trans_lt (G.degree_lt_card_verts r)
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D,hD,hcost⟩ := degreeThree_domination G hc hd
  obtain ⟨F,hFG,hF,hL⟩ := tree_of_connected_dominating G D hD
  refine ⟨F,hFG,hF,?_⟩
  have hcount := (Nat.cast_le (α := ℚ)).mpr hL
  rw [Nat.cast_sub (card_le_univ D)] at hcount
  have hcost' : 8 + 4 * (D.card : ℚ) ≤ 3 * Fintype.card V := by exact_mod_cast hcost
  linarith only [hcount,hcost']

end ManyLeaves.Literature.KleitmanWest
