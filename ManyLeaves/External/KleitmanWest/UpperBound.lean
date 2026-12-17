module

public import ManyLeaves.External.KleitmanWest.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
open Finset SimpleGraph

namespace ManyLeaves.Literature.KleitmanWest

private abbrev BlockVertex (m d : ℕ) := Fin m × Fin (d + 1)

variable {m d : ℕ} [NeZero m]

private def next : Equiv.Perm (Fin m) := Equiv.addRight 1

private def left (i : Fin m) : BlockVertex m d := (i, 0)
private def right (i : Fin m) : BlockVertex m d := (i, 1)
private def middle (i : Fin m) : BlockVertex m d := (i, 2)

private theorem zero_ne_one (hd : 3 ≤ d) : (0 : Fin (d + 1)) ≠ 1 := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'
  omega

private theorem two_ne_zero (hd : 3 ≤ d) : (2 : Fin (d + 1)) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  change 2 % (d + 1) = 0 at h'
  rw [Nat.mod_eq_of_lt (by omega)] at h'
  omega

private theorem two_ne_one (hd : 3 ≤ d) : (2 : Fin (d + 1)) ≠ 1 := by
  intro h
  have h' := congrArg Fin.val h
  change 2 % (d + 1) = 1 % (d + 1) at h'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  omega

private theorem next_ne (hm : 2 ≤ m) (i : Fin m) : next i ≠ i := by
  change i + 1 ≠ i
  intro h
  have h' := add_left_cancel (h.trans (add_zero i).symm)
  have h'' := congrArg Fin.val h'
  simp at h''
  omega

/-- A ring of copies of the complete graph with the edge between ports 0 and 1
removed. The left port of block `i` is joined to the right port of its successor. -/
private def ringGraph (hd : 3 ≤ d) : SimpleGraph (BlockVertex m d) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2 ∧
      ¬ ((u.2 = 0 ∧ v.2 = 1) ∨ (u.2 = 1 ∧ v.2 = 0))) ∨
    (∃ i, (u = left i ∧ v = right (next i)) ∨ (v = left i ∧ u = right (next i)))
  symm := by
    constructor
    intro u v h
    rcases h with ⟨hi, hn, hpair⟩ | ⟨i, h⟩
    · exact .inl ⟨hi.symm, Ne.symm hn, fun h => hpair (by tauto)⟩
    · exact .inr ⟨i, h.symm⟩
  loopless := by
    constructor
    intro u h
    rcases h with ⟨_, hn, _⟩ | ⟨i, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
    · exact hn rfl
    · exact zero_ne_one hd (congrArg Prod.snd (hi.symm.trans hj))
    · exact zero_ne_one hd (congrArg Prod.snd (hi.symm.trans hj))

private instance (hd : 3 ≤ d) : DecidableRel (ringGraph (m := m) hd).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ ∃ _ : Fin m, _))

private theorem bridge_adj (hd : 3 ≤ d) (i : Fin m) :
    (ringGraph hd).Adj (left i) (right (next i)) :=
  .inr ⟨i, .inl ⟨rfl, rfl⟩⟩

private theorem middle_reaches (hd : 3 ≤ d) (u : BlockVertex m d) :
    (ringGraph hd).Reachable (middle u.1) u := by
  by_cases he : (2 : Fin (d + 1)) = u.2
  · have h : middle u.1 = u := Prod.ext rfl he
    rw [h]
  · exact Adj.reachable (.inl ⟨rfl, he, by
      simp [middle, two_ne_zero hd, two_ne_one hd]⟩ :
      (ringGraph hd).Adj (middle u.1) u)

private theorem ring_connected (hd : 3 ≤ d) : (ringGraph (m := m) hd).Connected := by
  have step (i : Fin m) : (ringGraph hd).Reachable (middle i) (middle (next i)) :=
    (middle_reaches hd (left i)).trans
      ((bridge_adj hd i).reachable.trans (middle_reaches hd (right (next i))).symm)
  have reach (j : ℕ) (hj : j < m) :
      (ringGraph hd).Reachable (middle (0 : Fin m)) (middle (⟨j, hj⟩ : Fin m)) := by
    induction j with
    | zero => exact Reachable.rfl
    | succ j ih =>
      let i : Fin m := ⟨j, by omega⟩
      have h : next i = ⟨j + 1, hj⟩ := by
        apply Fin.ext
        change (i + 1).val = j + 1
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (a := 1) (by omega)]
        exact Nat.mod_eq_of_lt hj
      exact (ih (by omega)).trans (h ▸ step i)
  rw [connected_iff_exists_forall_reachable]
  exact ⟨middle 0, fun u => (reach u.1.val u.1.isLt).trans (middle_reaches hd u)⟩

private theorem external_right (hd : 3 ≤ d) (i : Fin m) :
    (ringGraph hd).Adj (right i) (left (next.symm i)) := by
  simpa using (bridge_adj hd (next.symm i)).symm

private theorem ring_degree (hm : 2 ≤ m) (hd : 3 ≤ d) (u : BlockVertex m d) :
    d ≤ (ringGraph hd).degree u := by
  classical
  let inBlock (a : Fin (d + 1)) : BlockVertex m d := (u.1, a)
  have block_inj : Function.Injective inBlock := fun _ _ h => congrArg Prod.snd h
  have h01 := zero_ne_one hd
  have portNeighbors {v : BlockVertex m d} (hport : u.2 = 0 ∨ u.2 = 1)
      (ha : (ringGraph hd).Adj u v) (hv : v.1 ≠ u.1) :
      d ≤ (ringGraph hd).degree u := by
    let S := ((univ : Finset (Fin (d + 1))).erase 0).erase 1
    have hc : S.card = d - 1 := by
      rw [card_erase_of_mem (by simp [h01.symm]), card_erase_of_mem (mem_univ _)]
      simp
    have hn : v ∉ S.image inBlock := by
      rintro hv'
      obtain ⟨a, _, h⟩ := mem_image.mp hv'
      have he : v.1 = (inBlock a).1 := congrArg Prod.fst h.symm
      exact hv he
    have hsub : insert v (S.image inBlock) ⊆ (ringGraph hd).neighborFinset u := by
      intro w hw
      rw [mem_neighborFinset]
      rcases mem_insert.mp hw with rfl | hw
      · exact ha
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
        have h1 := (mem_erase.mp ha).1
        have h0 := (mem_erase.mp (mem_erase.mp ha).2).1
        refine .inl ⟨rfl, ?_, ?_⟩
        · rcases hport with h | h <;> simp [inBlock, h, Ne.symm h0, Ne.symm h1]
        · simp [inBlock, h0, h1]
    have h := card_le_card hsub
    rw [card_insert_of_notMem hn, card_image_of_injective _ block_inj, hc,
      card_neighborFinset_eq_degree] at h
    omega
  by_cases h0 : u.2 = 0
  · have hu : u = left u.1 := Prod.ext rfl h0
    exact portNeighbors (.inl h0) (hu.symm ▸ bridge_adj hd u.1) (next_ne hm u.1)
  by_cases h1 : u.2 = 1
  · have hu : u = right u.1 := Prod.ext rfl h1
    apply portNeighbors (.inr h1) (hu.symm ▸ external_right hd u.1)
    intro e
    change next.symm u.1 = u.1 at e
    exact next_ne hm (next.symm u.1) (by simpa using e.symm)
  let S := (univ : Finset (Fin (d + 1))).erase u.2
  have hsub : S.image inBlock ⊆ (ringGraph hd).neighborFinset u := by
    intro w hw
    rw [mem_neighborFinset]
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    exact .inl ⟨rfl, ((mem_erase.mp ha).1).symm, by simp [h0, h1]⟩
  have h := card_le_card hsub
  rwa [card_image_of_injective _ block_inj, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel, card_neighborFinset_eq_degree] at h

private def inBlock (F : SimpleGraph (BlockVertex m d)) (i : Fin m) :
    SimpleGraph (Fin (d + 1)) :=
  F.comap fun a => (i, a)

private theorem ports_not_adj (hm : 2 ≤ m) (hd : 3 ≤ d)
    {F : SimpleGraph (BlockVertex m d)} (hF : F ≤ ringGraph hd) (i : Fin m) :
    ¬ (inBlock F i).Adj 0 1 := by
  intro h
  rcases hF h with ⟨_, _, hn⟩ | ⟨j, ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩⟩
  · exact hn (.inl ⟨rfl, rfl⟩)
  · have hij : i = j := congrArg Prod.fst h₀
    have hn : i = next j := congrArg Prod.fst h₁
    exact next_ne hm j (hn.symm.trans hij)
  · exact zero_ne_one hd (congrArg Prod.snd h₀)

omit [NeZero m] in
private theorem degree_ne_one_of_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hne : a ≠ b) :
    G.degree v ≠ 1 := by
  intro h
  obtain ⟨w, _, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp h
  exact hne ((hw a ha).trans (hw b hb).symm)

omit [NeZero m] in
private theorem eq_of_isolated_reachable {V : Type*} {G : SimpleGraph V} {v w : V}
    (h : ∀ z, ¬ G.Adj v z) (hreach : G.Reachable v w) : v = w := by
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => rfl
  | cons ha _ => exact (h _ ha).elim

omit [NeZero m] in
private theorem path_internal_vertex {V : Type*} {G : SimpleGraph V} {a b : V}
    (hne : a ≠ b) (hn : ¬ G.Adj a b) (hr : G.Reachable a b) :
    ∃ v w : V, v ≠ a ∧ v ≠ b ∧ a ≠ w ∧ G.Adj v a ∧ G.Adj v w := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ v _ hav p =>
    cases p with
    | nil => exact (hn hav).elim
    | @cons _ w _ hvw p =>
      have hav' : a ≠ w := by
        intro h
        have hs := (List.nodup_cons.mp hp.support_nodup).1
        exact hs (by simp [Walk.support, h])
      refine ⟨v, w, hav.ne.symm, ?_, hav', hav.symm, hvw⟩
      exact fun h => hn (h ▸ hav)

private def nonleavesIn (F : SimpleGraph (BlockVertex m d)) [DecidableRel F.Adj]
    (i : Fin m) : Finset (Fin (d + 1)) :=
  univ.filter fun a => F.degree (i, a) ≠ 1

private def bridgeUsed (F : SimpleGraph (BlockVertex m d)) [DecidableRel F.Adj]
    (i : Fin m) : ℕ :=
  if F.Adj (left i) (right (next i)) then 1 else 0

private theorem bridgeUsed_le_one (F : SimpleGraph (BlockVertex m d)) [DecidableRel F.Adj]
    (i : Fin m) : bridgeUsed F i ≤ 1 := by
  unfold bridgeUsed
  split <;> decide

private theorem left_nonleaf {F : SimpleGraph (BlockVertex m d)} [DecidableRel F.Adj]
    (hm : 2 ≤ m) (i : Fin m) (h : F.Adj (left i) (right (next i)))
    (ha : ∃ a, (inBlock F i).Adj 0 a) : 0 ∈ nonleavesIn F i := by
  obtain ⟨a, ha⟩ := ha
  apply mem_filter.mpr
  refine ⟨mem_univ _, degree_ne_one_of_two h ha ?_⟩
  intro he
  exact next_ne hm i (congrArg Prod.fst he)

private theorem right_nonleaf {F : SimpleGraph (BlockVertex m d)} [DecidableRel F.Adj]
    (hm : 2 ≤ m) (i : Fin m) (h : F.Adj (left (next.symm i)) (right i))
    (ha : ∃ a, (inBlock F i).Adj 1 a) : 1 ∈ nonleavesIn F i := by
  obtain ⟨a, ha⟩ := ha
  apply mem_filter.mpr
  refine ⟨mem_univ _, degree_ne_one_of_two h.symm ha ?_⟩
  intro he
  have he' : next.symm i = i := congrArg Prod.fst he
  exact next_ne hm (next.symm i) (by simpa using he'.symm)

/-- A connected block has an internal nonleaf and one more for each retained bridge.
A block with two components either pays for a missing bridge or has a nonleaf port. -/
private theorem block_nonleaf_count {F : SimpleGraph (BlockVertex m d)} [DecidableRel F.Adj]
    (hm : 2 ≤ m) (hd : 3 ≤ d) (hF : F ≤ ringGraph hd) (i : Fin m) :
    3 + bridgeUsed F i + bridgeUsed F (next.symm i) ≤
      (nonleavesIn F i).card + 2 * Nat.card (inBlock F i).ConnectedComponent := by
  classical
  let K := inBlock F i
  let c := Nat.card K.ConnectedComponent
  have hc : 0 < c := Nat.card_pos
  have hl := bridgeUsed_le_one F i
  have hr := bridgeUsed_le_one F (next.symm i)
  by_cases hc1 : c = 1
  · have hK : K.Connected := card_connectedComponent_eq_one_iff.mp hc1
    have h01 := zero_ne_one hd
    obtain ⟨v, w, hv0, hv1, hw, ha, hb⟩ :=
      path_internal_vertex h01 (ports_not_adj hm hd hF i) (hK 0 1)
    have hv : v ∈ nonleavesIn F i :=
      mem_filter.mpr ⟨mem_univ _, degree_ne_one_of_two ha hb
        (fun e => hw (congrArg Prod.snd e))⟩
    have lEx : ∃ a, K.Adj 0 a := ⟨v, ha.symm⟩
    have rEx : ∃ a, K.Adj 1 a := by
      obtain ⟨_, _, _, _, _, h, _⟩ := path_internal_vertex h01.symm
        (fun h => ports_not_adj hm hd hF i h.symm) (hK 1 0)
      exact ⟨_, h.symm⟩
    let ports := ({0, 1} : Finset (Fin (d + 1))).filter fun a =>
      (a = 0 ∧ F.Adj (left i) (right (next i))) ∨
        (a = 1 ∧ F.Adj (left (next.symm i)) (right i))
    have hports : ports ⊆ nonleavesIn F i := by
      intro a ha
      rcases (mem_filter.mp ha).2 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact left_nonleaf hm i h lEx
      · exact right_nonleaf hm i h rEx
    have hnv : v ∉ ports := by simp [ports, hv0, hv1]
    have hcard : ports.card = bridgeUsed F i + bridgeUsed F (next.symm i) := by
      have hnext : next (next.symm i) = i := next.apply_symm_apply i
      by_cases hL : F.Adj (left i) (right (next i)) <;>
        by_cases hR : F.Adj (left (next.symm i)) (right i) <;>
        simp [ports, bridgeUsed, filter_insert, filter_singleton, hL, hR, hnext, h01, h01.symm]
    have hbound := card_le_card (insert_subset hv hports)
    rw [card_insert_of_notMem hnv, hcard] at hbound
    change _ ≤ _ + 2 * c
    omega
  by_cases hc2 : c = 2
  · by_cases hL : F.Adj (left i) (right (next i))
    · by_cases hR : F.Adj (left (next.symm i)) (right i)
      · suffices hcard : 0 < (nonleavesIn F i).card by
          change _ ≤ _ + 2 * c
          omega
        by_contra! hcard
        have empty : nonleavesIn F i = ∅ := card_eq_zero.mp (by omega)
        have iso0 (a : Fin (d + 1)) : ¬ K.Adj 0 a := by
          intro h
          simpa [empty] using left_nonleaf hm i hL ⟨a, h⟩
        have iso1 (a : Fin (d + 1)) : ¬ K.Adj 1 a := by
          intro h
          simpa [empty] using right_nonleaf hm i hR ⟨a, h⟩
        let C := K.connectedComponentMk
        have h01 : C 0 ≠ C 1 := fun h =>
          zero_ne_one hd (eq_of_isolated_reachable iso0 (ConnectedComponent.eq.mp h))
        have h02 : C 0 ≠ C 2 := fun h =>
          two_ne_zero hd (eq_of_isolated_reachable iso0 (ConnectedComponent.eq.mp h)).symm
        have h12 : C 1 ≠ C 2 := fun h =>
          two_ne_one hd (eq_of_isolated_reachable iso1 (ConnectedComponent.eq.mp h)).symm
        let := Fintype.ofFinite K.ConnectedComponent
        have h3 : 3 ≤ c := by
          have h := card_le_univ ({C 0, C 1, C 2} : Finset K.ConnectedComponent)
          simpa [c, Nat.card_eq_fintype_card, h01, h02, h12] using h
        omega
      · have hR' : bridgeUsed F (next.symm i) = 0 := by
          simpa [bridgeUsed] using hR
        change _ ≤ _ + 2 * c
        omega
    · have hL' : bridgeUsed F i = 0 := ite_eq_right hL
      change _ ≤ _ + 2 * c
      omega
  · change _ ≤ _ + 2 * c
    omega

/-- Every edge is internal to one block or is one of the retained bridges. -/
private theorem tree_edge_count {F : SimpleGraph (BlockVertex m d)} [DecidableRel F.Adj]
    (hd : 3 ≤ d) (hF : F ≤ ringGraph hd) :
    F.edgeFinset.card ≤ (∑ i : Fin m, (inBlock F i).edgeSet.ncard) + ∑ i, bridgeUsed F i := by
  classical
  let edges (i : Fin m) := (inBlock F i).edgeFinset.image (Sym2.map fun a => (i, a))
  let bridges := (univ : Finset (Fin m)).filter fun i => F.Adj (left i) (right (next i))
  let bridge (i : Fin m) : Sym2 (BlockVertex m d) := s(left i, right (next i))
  have hsub : F.edgeFinset ⊆ (univ.biUnion edges) ∪ bridges.image bridge := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      have ha : F.Adj u v := mem_edgeFinset.mp he
      rcases hF ha with ⟨h, _, _⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · apply mem_union_left
        refine mem_biUnion.mpr ⟨u.1, mem_univ _, mem_image.mpr ?_⟩
        have hv : (u.1, v.2) = v := Prod.ext h rfl
        have ha' : (inBlock F u.1).Adj u.2 v.2 := by
          change F.Adj (u.1, u.2) (u.1, v.2)
          simpa only [hv, Prod.eta] using ha
        exact ⟨s(u.2, v.2), mem_edgeFinset.mpr ha', by simp [Sym2.map_mk, hv]⟩
      · exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩)
      · exact mem_union_right _
          (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ha.symm⟩, Sym2.eq_swap⟩)
  have hblocks : (univ.biUnion edges).card ≤ ∑ i, (inBlock F i).edgeSet.ncard := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    apply card_image_le.trans_eq
    rw [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card]
    rfl
  have hb : (bridges.image bridge).card ≤ ∑ i, bridgeUsed F i := by
    apply card_image_le.trans_eq
    simp [bridgeUsed, bridges, sum_boole]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add hblocks hb))

/-- The forest edge count controls the total number of components in the blocks.
Summing the local bounds gives the deficit of at most two among the three
nonleaves per block in the sharpness construction. -/
private theorem ring_leaf_count {F : SimpleGraph (BlockVertex m d)}
    (hm : 2 ≤ m) (hd : 3 ≤ d) (hF : F ≤ ringGraph hd) (hT : F.IsTree) :
    leafCount F + 3 * m ≤ m * (d + 1) + 2 := by
  classical
  let c (i : Fin m) := Nat.card (inBlock F i).ConnectedComponent
  let b := ∑ i : Fin m, bridgeUsed F i
  let n := m * (d + 1)
  have hcard : Fintype.card (BlockVertex m d) = n := by simp [n]
  have hTree := hT.card_edgeFinset
  rw [hcard] at hTree
  have hForest (i : Fin m) :
      (inBlock F i).edgeSet.ncard + c i = d + 1 := by
    let f : Fin (d + 1) ↪ BlockVertex m d :=
      ⟨fun a => (i, a), fun _ _ h => congrArg Prod.snd h⟩
    have ha : (inBlock F i).IsAcyclic := hT.isAcyclic.of_comap f
    simpa [c, Nat.card_eq_fintype_card] using ha.ncard_edgeSet_add_card_connectedComponent
  have hsumForest :
      (∑ i : Fin m, (inBlock F i).edgeSet.ncard) + ∑ i, c i = n := by
    rw [← sum_add_distrib]
    simp [hForest, n]
  have hEdges : F.edgeFinset.card ≤ (∑ i : Fin m, (inBlock F i).edgeSet.ncard) + b :=
    tree_edge_count hd hF
  have hComp : (∑ i : Fin m, c i) ≤ b + 1 := by omega
  have hCounts :
      3 * m + b + b ≤ (∑ i : Fin m, (nonleavesIn F i).card) + 2 * ∑ i, c i := by
    have hs := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) =>
      block_nonleaf_count hm hd hF i
    simpa [sum_add_distrib, ← mul_sum, Nat.mul_comm 3, next.symm.sum_comp, b, c] using hs
  have hNonleaves : leafCount F + (∑ i : Fin m, (nonleavesIn F i).card) = n := by
    have hs := card_filter_add_card_filter_not (s := (univ : Finset (BlockVertex m d)))
      (fun v => F.degree v = 1)
    have hsplit : ((univ : Finset (BlockVertex m d)).filter (fun v => F.degree v ≠ 1)).card =
        ∑ i : Fin m, (nonleavesIn F i).card := by
      have hs := Fintype.sum_prod_type (fun v : BlockVertex m d =>
        if F.degree v ≠ 1 then (1 : ℕ) else 0)
      change (∑ v : BlockVertex m d, if F.degree v ≠ 1 then 1 else 0) =
        (∑ i : Fin m, ∑ a : Fin (d + 1), if F.degree (i, a) ≠ 1 then 1 else 0) at hs
      simpa only [sum_boole, Nat.cast_id, nonleavesIn] using hs
    simpa [leafCount, hsplit, hcard] using hs
  omega

omit [NeZero m] in
private theorem one_block_bound {n : ℕ} (hn : 3 ≤ n) {F : SimpleGraph (Fin n)}
    (hT : F.IsTree) : leafCount F + 1 ≤ n := by
  classical
  have hl : leafCount F ≤ n := by
    simpa [leafCount] using card_le_univ (univ.filter fun v => F.degree v = 1)
  by_contra! h
  have hFull : (univ.filter fun v => F.degree v = 1) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simpa [leafCount] using h)
  have hall (v : Fin n) : F.degree v = 1 := by
    have hv : v ∈ univ.filter (fun v => F.degree v = 1) := hFull.symm ▸ mem_univ v
    exact (mem_filter.mp hv).2
  have hsum := F.sum_degrees_eq_twice_card_edges
  have ht := hT.card_edgeFinset
  simp [hall] at hsum
  rw [Fintype.card_fin] at ht
  omega

/-- Kleitman–West's ring of almost-complete blocks gives the upper bound in
Theorem 1 when the order is divisible by one more than the minimum degree. -/
theorem divisibleOrderUpperBound : DivisibleOrderUpperBound := by
  classical
  intro n d hd hn hdiv
  obtain ⟨m, hm⟩ := hdiv
  have hmul : m * (d + 1) = n := by simpa [Nat.mul_comm] using hm.symm
  have hmpos : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    simp [hm0] at hmul
    omega
  suffices h : ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj), H.Connected ∧
      (∀ v, d ≤ H.degree v) ∧ ∀ F : SimpleGraph (Fin n), F ≤ H → F.IsTree →
        leafCount F + 3 * m ≤ n + 2 by
    obtain ⟨H, inst, hc, hdeg, hleaf⟩ := h
    refine ⟨H, inst, hc, hdeg, fun F hF hT => ?_⟩
    have hbound : (leafCount F : ℚ) + 3 * m ≤ n + 2 := by exact_mod_cast hleaf F hF hT
    have hform : (((d : ℚ) - 2) / (d + 1)) * n = (n : ℚ) - 3 * m := by
      have hnq : (m : ℚ) * ((d : ℚ) + 1) = n := by exact_mod_cast hmul
      rw [← hnq]
      field_simp
      ring
    rw [hform]
    linarith only [hbound]
  by_cases hm1 : m = 1
  · have hn' : n = d + 1 := by simpa [hm1] using hmul.symm
    let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨⊤, inferInstance, connected_top, fun v => ?_, fun F _ hT => ?_⟩
    · simp
      omega
    · have hb := one_block_bound (by omega : 3 ≤ n) hT
      omega
  have hm2 : 2 ≤ m := by omega
  let : NeZero m := ⟨by omega⟩
  let e : BlockVertex m d ≃ Fin n := finProdFinEquiv.trans (finCongr hmul)
  let G : SimpleGraph (BlockVertex m d) := ringGraph hd
  let H : SimpleGraph (Fin n) := G.map e
  let iso : G ≃g H := Iso.map e G
  refine ⟨H, inferInstance, iso.connected_iff.mp (ring_connected hd), ?_, ?_⟩
  · intro v
    have hv := ring_degree hm2 hd (e.symm v)
    rw [← iso.degree_eq (e.symm v)] at hv
    change d ≤ H.degree (e (e.symm v)) at hv
    rwa [e.apply_symm_apply] at hv
  · intro F hF hT
    let K := F.comap e
    let fIso : K ≃g F := Iso.comap e F
    have hKG : K ≤ G := fun _ _ h => iso.map_adj_iff.mp (hF h)
    have hk := ring_leaf_count hm2 hd hKG (fIso.isTree_iff.mpr hT)
    rwa [leafCount_iso fIso, hmul] at hk

end ManyLeaves.Literature.KleitmanWest
