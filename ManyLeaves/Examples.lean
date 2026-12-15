module

public import ManyLeaves.PaperStages

@[expose] public section
open SimpleGraph Finset
namespace ManyLeaves

/-- Computable leaf count of the graph determined by an edge set `E`. -/
def treeLeafCount {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) : ℕ :=
  (univ.filter fun v => (outputGraph E).degree v = 1).card

theorem treeLeafCount_eq_leaves_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {E : Finset (V × V)} (hle : outputGraph E ≤ G) :
    treeLeafCount E = (leaves (G.toSubgraph (outputGraph E) hle)).card := by
  classical
  unfold treeLeafCount leaves
  congr 1
  ext v
  simp

/-- Complete graph `K_n` as a Boolean adjacency matrix. -/
def completeMatrix (n : ℕ) : AdjMatrix n where
  adj u v := decide (u ≠ v)
  symm u v := by simp [ne_comm]
  loopless v := by simp

theorem completeMatrix_connected {n : ℕ} (hn : 0 < n) : (completeMatrix n).toSimpleGraph.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h; exact .refl _
  · exact SimpleGraph.Adj.reachable (by simp [AdjMatrix.toSimpleGraph, completeMatrix, h])

theorem completeMatrix_degree {n : ℕ} (v : Fin n) :
    (completeMatrix n).toSimpleGraph.degree v = n - 1 := by
  have h : (completeMatrix n).toSimpleGraph.neighborFinset v = univ.erase v := by
    ext u
    rw [SimpleGraph.mem_neighborFinset]
    simp [AdjMatrix.toSimpleGraph, completeMatrix, ne_comm]
  rw [← card_neighborFinset_eq_degree, h, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

/-- Helper for `K_8`: when `covered G C = univ`, `findMoveCosted` immediately returns `none`. -/
private theorem findMoveCosted_none_of_covered_univ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {vs : List V} (hv : ∀ v, v ∈ vs)
    {d i : ℕ} {C : Finset V} (hcov : covered G C = univ) :
    (findMoveCosted G vs d i C).1 = none := by
  rw [findMoveCosted_none_iff hv]
  intro m hm
  cases m with
  | e1 l w => exact hm.2.1 (hcov ▸ mem_univ w)
  | e2 l =>
    have hfresh : freshNeighbors G C l = ∅ := by
      simp [freshNeighbors, hcov]
    have := hm.2
    rw [hfresh, card_empty] at this
    omega
  | e3 l u w =>
    have h2 : covered G (covered G C) = univ := by
      rw [hcov]
      ext x; simp
    exact hm.2.2.2.2 (h2 ▸ mem_univ w)

/-- Certified execution of the algorithm on `K_8` (the 8-vertex complete graph):
it selects root `0`, performs 4 stage-exit scans with no moves, outputs the 7-leaf star,
and satisfies both the Theorem 1 leaf bound and the `6 * n^4` step bound. -/
theorem k8_algorithm_example :
    let G := (completeMatrix 8).toSimpleGraph
    let out := constructTreeMatrix (Nat.zero_lt_succ 7) (completeMatrix 8) 7
    out.root = 0 ∧
      out.scans = 4 ∧
      out.edges.card = 7 ∧
      treeLeafCount out.edges = 7 ∧
      (∃ hle : outputGraph out.edges ≤ G,
        let T := G.toSubgraph (outputGraph out.edges) hle
        T.IsSpanning ∧ T.coe.IsTree ∧ 25200 * 8 ≤ 46189 * (leaves T).card) ∧
      out.totalSteps ≤ 6 * 8 ^ 4 := by
  have hG : (completeMatrix 8).toSimpleGraph.Connected := completeMatrix_connected (Nat.zero_lt_succ 7)
  have hmin : ∀ v : Fin 8, 7 ≤ (completeMatrix 8).toSimpleGraph.degree v := fun v => by
    rw [completeMatrix_degree]
  have hspec := degree_seven_matrix_spec (Nat.zero_lt_succ 7) (completeMatrix 8) hG hmin
  dsimp only at hspec ⊢
  have hroot : (maxDegreeRoot (completeMatrix 8).toSimpleGraph (List.finRange 8) ⟨0, Nat.zero_lt_succ 7⟩).1 = 0 := by
    have hdeg : ∀ v : Fin 8, (completeMatrix 8).toSimpleGraph.degree v = 7 := fun v => by
      rw [completeMatrix_degree]
    have haux : ∀ (ws : List (Fin 8)) (steps : ℕ),
        (maxDegreeRootAux (completeMatrix 8).toSimpleGraph 8 ws 0 7 steps).1 = 0 := by
      intro ws
      induction ws with
      | nil => intro steps; rfl
      | cons w ws ih =>
        intro steps
        have hdef : maxDegreeRootAux (completeMatrix 8).toSimpleGraph 8 (w :: ws) 0 7 steps =
            maxDegreeRootAux (completeMatrix 8).toSimpleGraph 8 ws 0 7 (steps + 8) := by
          change (if 7 < (completeMatrix 8).toSimpleGraph.degree w then
            maxDegreeRootAux (completeMatrix 8).toSimpleGraph 8 ws w
              ((completeMatrix 8).toSimpleGraph.degree w) (steps + 8)
            else maxDegreeRootAux (completeMatrix 8).toSimpleGraph 8 ws 0 7 (steps + 8)) = _
          simp [hdeg w]
        rw [hdef]
        exact ih (steps + 8)
    have hfin : List.finRange 8 = 0 :: (List.finRange 8).tail := by decide
    unfold maxDegreeRoot
    rw [hfin]
    dsimp only
    rw [hdeg 0]
    exact haux _ _
  have hcov0 : covered (completeMatrix 8).toSimpleGraph ({0} : Finset (Fin 8)) = univ := by
    ext v
    by_cases hv : v = 0
    · subst hv; simp
    · simp [AdjMatrix.toSimpleGraph, completeMatrix, Ne.symm hv]
  have hstage (i : ℕ) :
      let r := runStage (completeMatrix 8).toSimpleGraph (List.finRange 8) 7 i 9 ⟨{0}, [0]⟩
      r.state = ⟨{0}, [0]⟩ ∧ r.scans = 1 := by
    have hnone := findMoveCosted_none_of_covered_univ (G := (completeMatrix 8).toSimpleGraph)
      (vs := List.finRange 8) (d := 7) (i := i) List.mem_finRange hcov0
    dsimp only
    unfold runStage
    simp [hnone]
  have hstages :
      let st := runStages (completeMatrix 8).toSimpleGraph (List.finRange 8) 7 0 (lastStage 7)
      st.state = ⟨{0}, [0]⟩ ∧ st.scans = 4 := by
    rw [degree_seven_stages.1]
    have h0 := hstage 0
    have h1 := hstage 1
    have h2 := hstage 2
    have h3 := hstage 3
    simp only [runStages, List.length_finRange] at h0 h1 h2 h3 ⊢
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    exact ⟨rfl, rfl⟩
  have hedges : (constructTreeMatrix (Nat.zero_lt_succ 7) (completeMatrix 8) 7).edges =
      (univ.erase (0 : Fin 8)).image (fun w => ((0 : Fin 8), w)) := by
    unfold constructTreeMatrix constructTreeFin constructManyLeavesTree
    dsimp only
    rw [hroot, replayCosted_fst, hstages.1]
    have hrep : replay (completeMatrix 8).toSimpleGraph 0 [0] =
        ⟨univ, (univ.erase (0 : Fin 8)).image (fun w => ((0 : Fin 8), w))⟩ := by
      have hnb : (completeMatrix 8).toSimpleGraph.neighborFinset 0 \ {0} = univ.erase 0 := by
        ext v
        rw [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_singleton, mem_erase]
        simp [AdjMatrix.toSimpleGraph, completeMatrix, ne_comm]
      have hseen : ({0} : Finset (Fin 8)) ∪ univ.erase 0 = univ := by
        ext v
        by_cases hv : v = 0 <;> simp [hv]
      simp [replay, PartialTree.expand, PartialTree.add, hnb, hseen]
    rw [hrep]
    simp [attachFromWitnesses]
  have hcard : (constructTreeMatrix (Nat.zero_lt_succ 7) (completeMatrix 8) 7).edges.card = 7 := by
    rw [hedges, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
  have hleaf : treeLeafCount (constructTreeMatrix (Nat.zero_lt_succ 7) (completeMatrix 8) 7).edges = 7 := by
    rw [hedges]
    unfold treeLeafCount
    let E := (univ.erase (0 : Fin 8)).image (fun w => ((0 : Fin 8), w))
    have hdeg_star (v : Fin 8) : (outputGraph E).degree v = if v = 0 then 7 else 1 := by
      by_cases hv : v = 0
      · subst hv
        have hnb : (outputGraph E).neighborFinset 0 = univ.erase 0 := by
          ext u
          rw [SimpleGraph.mem_neighborFinset]
          simp [E, outputGraph, ne_comm]
        rw [← card_neighborFinset_eq_degree, hnb, card_erase_of_mem (mem_univ 0),
          card_univ, Fintype.card_fin]
        simp
      · have hnb : (outputGraph E).neighborFinset v = {0} := by
          ext u
          rw [SimpleGraph.mem_neighborFinset, mem_singleton]
          simp only [E, outputGraph, mem_image, mem_erase, mem_univ, and_true, Prod.mk.injEq]
          constructor
          · rintro ⟨_, ⟨w, _, rfl, _⟩ | ⟨w, _, rfl, _⟩⟩
            · exact (hv rfl).elim
            · rfl
          · rintro rfl
            exact ⟨hv, .inr ⟨v, hv, rfl, rfl⟩⟩
        rw [← card_neighborFinset_eq_degree, hnb, card_singleton]
        simp [hv]
    have hfilt : (univ.filter fun v : Fin 8 => (outputGraph E).degree v = 1) = univ.erase 0 := by
      ext v
      rw [mem_filter, mem_erase, hdeg_star]
      by_cases hv : v = 0 <;> simp [hv]
    change (univ.filter fun v : Fin 8 => (outputGraph E).degree v = 1).card = 7
    rw [hfilt, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
  have hroot_out : (constructTreeMatrix (Nat.zero_lt_succ 7) (completeMatrix 8) 7).root = 0 := by
    unfold constructTreeMatrix constructTreeFin constructManyLeavesTree
    exact hroot
  have hscans : (constructTreeMatrix (Nat.zero_lt_succ 7) (completeMatrix 8) 7).scans = 4 := by
    unfold constructTreeMatrix constructTreeFin constructManyLeavesTree
    dsimp only
    rw [hroot]
    exact hstages.2
  exact ⟨hroot_out, hscans, hcard, hleaf, hspec.2.1, hspec.2.2.2⟩

/-- The 7-regular prism graph `K_7 □ K_2` on 14 vertices. -/
def prismK7 : AdjMatrix 14 where
  adj u v :=
    if u = v then false
    else decide ((u.val < 7 ∧ v.val < 7) ∨ (7 ≤ u.val ∧ 7 ≤ v.val) ∨
      u.val + 7 = v.val ∨ v.val + 7 = u.val)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']; grind
  loopless v := by simp

theorem prismK7_connected : prismK7.toSimpleGraph.Connected := by
  have : Nonempty (Fin 14) := ⟨0⟩
  have h07 : prismK7.toSimpleGraph.Adj 0 7 := by decide
  have reach0 : ∀ v : Fin 14, prismK7.toSimpleGraph.Reachable 0 v := by
    intro v
    by_cases h0 : v = 0
    · subst h0; exact .refl _
    · by_cases hv : v.val < 7
      · exact SimpleGraph.Adj.reachable (by
          show prismK7.adj 0 v = true
          simp [prismK7, Ne.symm h0, hv])
      · by_cases h7 : v = 7
        · subst h7; exact h07.reachable
        · have h7v : prismK7.toSimpleGraph.Adj 7 v := by
            show prismK7.adj 7 v = true
            have hge : 7 ≤ v.val := by omega
            simp [prismK7, Ne.symm h7, hge]
          exact h07.reachable.trans h7v.reachable
  exact (connected_iff_exists_forall_reachable (G := prismK7.toSimpleGraph)).mpr ⟨0, reach0⟩

theorem prismK7_min_degree (v : Fin 14) : 7 ≤ prismK7.toSimpleGraph.degree v := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hv : v.val < 7
  · let f : Fin 7 → Fin 14 := fun i => ⟨i.val, by omega⟩
    have hf : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
    let clique : Finset (Fin 14) := univ.image f
    let partner : Fin 14 := ⟨v.val + 7, by omega⟩
    have hsub : insert partner (clique.erase v) ⊆ prismK7.toSimpleGraph.neighborFinset v := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset]
      show prismK7.adj v u = true
      rcases mem_insert.mp hu with rfl | hu
      · have hne : v ≠ partner := by intro h; have := congrArg Fin.val h; dsimp [partner] at this; omega
        simp [prismK7, hne, partner]
      · obtain ⟨hne, hmem⟩ := mem_erase.mp hu
        obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
        simp [prismK7, Ne.symm hne, hv, f, i.isLt]
    have hvmem : v ∈ clique := mem_image.mpr ⟨⟨v.val, hv⟩, mem_univ _, rfl⟩
    have hpnot : partner ∉ clique.erase v := by
      intro h
      obtain ⟨i, _, hi⟩ := mem_image.mp (mem_erase.mp h).2
      have := congrArg Fin.val hi
      dsimp [f, partner] at this
      omega
    have hcard : (insert partner (clique.erase v)).card = 7 := by
      rw [card_insert_of_notMem hpnot, card_erase_of_mem hvmem,
        card_image_of_injective _ hf, card_univ, Fintype.card_fin]
    have := card_le_card hsub
    omega
  · let f : Fin 7 → Fin 14 := fun i => ⟨i.val + 7, by omega⟩
    have hf : Function.Injective f := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    let clique : Finset (Fin 14) := univ.image f
    let partner : Fin 14 := ⟨v.val - 7, by omega⟩
    have hge : 7 ≤ v.val := by omega
    have hsub : insert partner (clique.erase v) ⊆ prismK7.toSimpleGraph.neighborFinset v := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset]
      show prismK7.adj v u = true
      rcases mem_insert.mp hu with rfl | hu
      · have hne : v ≠ partner := by intro h; have := congrArg Fin.val h; dsimp [partner] at this; omega
        have hadd : partner.val + 7 = v.val := by dsimp [partner]; omega
        simp [prismK7, hne, hadd]
      · obtain ⟨hne, hmem⟩ := mem_erase.mp hu
        obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
        have hi : 7 ≤ (f i).val := by dsimp [f]; omega
        simp [prismK7, Ne.symm hne, hge, hi]
    have hvmem : v ∈ clique := mem_image.mpr ⟨⟨v.val - 7, by omega⟩, mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
    have hpnot : partner ∉ clique.erase v := by
      intro h
      obtain ⟨i, _, hi⟩ := mem_image.mp (mem_erase.mp h).2
      have := congrArg Fin.val hi
      dsimp [f, partner] at this
      omega
    have hcard : (insert partner (clique.erase v)).card = 7 := by
      rw [card_insert_of_notMem hpnot, card_erase_of_mem hvmem,
        card_image_of_injective _ hf, card_univ, Fintype.card_fin]
    have := card_le_card hsub
    omega

/-- Certified execution of the algorithm on `K_7 □ K_2` (7-regular, 14 vertices). -/
theorem prismK7_algorithm_example :
    let G := prismK7.toSimpleGraph
    let out := constructTreeMatrix (by decide : 0 < 14) prismK7 7
    (∃ hle : outputGraph out.edges ≤ G,
      let T := G.toSubgraph (outputGraph out.edges) hle
      T.IsSpanning ∧ T.coe.IsTree ∧ 25200 * 14 ≤ 46189 * (leaves T).card) ∧
      out.totalSteps ≤ 6 * 14 ^ 4 :=
  degree_seven_algorithm_spec (by decide) prismK7.toSimpleGraph prismK7_connected prismK7_min_degree

/-- Two `K_8` cliques joined by a single bridge `(3, 11)` on 16 vertices.
Vertices `3` and `11` have degree 8 while all other vertices have degree 7,
exercising both maximum-degree root selection and stage expansion. -/
def barbellShifted : AdjMatrix 16 where
  adj u v :=
    if u = v then false
    else decide ((u.val < 8 ∧ v.val < 8) ∨ (8 ≤ u.val ∧ 8 ≤ v.val) ∨
      (u.val = 3 ∧ v.val = 11) ∨ (u.val = 11 ∧ v.val = 3))
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']; grind
  loopless v := by simp

theorem barbellShifted_connected : barbellShifted.toSimpleGraph.Connected := by
  have : Nonempty (Fin 16) := ⟨3⟩
  have hbridge : barbellShifted.toSimpleGraph.Adj 3 11 := by decide
  have reach3 : ∀ v : Fin 16, barbellShifted.toSimpleGraph.Reachable 3 v := by
    intro v
    by_cases h3 : v = 3
    · subst h3; exact .refl _
    · by_cases hv : v.val < 8
      · exact SimpleGraph.Adj.reachable (by
          show barbellShifted.adj 3 v = true
          simp [barbellShifted, Ne.symm h3, hv])
      · by_cases h11 : v = 11
        · subst h11; exact hbridge.reachable
        · have h11v : barbellShifted.toSimpleGraph.Adj 11 v := by
            show barbellShifted.adj 11 v = true
            have hge : 8 ≤ v.val := by omega
            simp [barbellShifted, Ne.symm h11, hge]
          exact hbridge.reachable.trans h11v.reachable
  exact (connected_iff_exists_forall_reachable (G := barbellShifted.toSimpleGraph)).mpr ⟨3, reach3⟩

theorem barbellShifted_min_degree (v : Fin 16) : 7 ≤ barbellShifted.toSimpleGraph.degree v := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hv : v.val < 8
  · let f : Fin 8 → Fin 16 := fun i => ⟨i.val, by omega⟩
    have hf : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
    let clique : Finset (Fin 16) := univ.image f
    have hsub : clique.erase v ⊆ barbellShifted.toSimpleGraph.neighborFinset v := by
      intro u hu
      obtain ⟨hne, hu8⟩ := mem_erase.mp hu
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu8
      rw [SimpleGraph.mem_neighborFinset]
      show barbellShifted.adj v (f i) = true
      simp [barbellShifted, Ne.symm hne, hv, f, i.isLt]
    have hvmem : v ∈ clique := mem_image.mpr ⟨⟨v.val, hv⟩, mem_univ _, rfl⟩
    have hcard : clique.card = 8 := by
      rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
    have := card_le_card hsub
    rw [card_erase_of_mem hvmem, hcard] at this
    omega
  · let f : Fin 8 → Fin 16 := fun i => ⟨i.val + 8, by omega⟩
    have hf : Function.Injective f := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    let clique : Finset (Fin 16) := univ.image f
    have hge : 8 ≤ v.val := by omega
    have hsub : clique.erase v ⊆ barbellShifted.toSimpleGraph.neighborFinset v := by
      intro u hu
      obtain ⟨hne, hu8⟩ := mem_erase.mp hu
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu8
      rw [SimpleGraph.mem_neighborFinset]
      show barbellShifted.adj v (f i) = true
      have hi : 8 ≤ (f i).val := by dsimp [f]; omega
      simp [barbellShifted, Ne.symm hne, hge, hi]
    have hvmem : v ∈ clique := mem_image.mpr ⟨⟨v.val - 8, by omega⟩, mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
    have hcard : clique.card = 8 := by
      rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
    have := card_le_card hsub
    rw [card_erase_of_mem hvmem, hcard] at this
    omega

/-- Certified execution of the algorithm on `barbellShifted` (16 vertices, min degree 7). -/
theorem barbellShifted_algorithm_example :
    let G := barbellShifted.toSimpleGraph
    let out := constructTreeMatrix (by decide : 0 < 16) barbellShifted 7
    (∀ v, G.degree v ≤ G.degree out.root) ∧
      (∃ hle : outputGraph out.edges ≤ G,
        let T := G.toSubgraph (outputGraph out.edges) hle
        T.IsSpanning ∧ T.coe.IsTree ∧ 25200 * 16 ≤ 46189 * (leaves T).card) ∧
      out.scans ≤ 16 ∧
      out.totalSteps ≤ 6 * 16 ^ 4 :=
  degree_seven_matrix_spec (by decide : 0 < 16) barbellShifted
    barbellShifted_connected barbellShifted_min_degree

/-- Expanding 11 covers all remaining vertices. The attempted expansion of 8
adds no child, leaving 8 among the fourteen degree-one vertices. -/
theorem barbell_empty_expansion :
    let T := replay barbellShifted.toSimpleGraph 3 [8, 11, 3]
    8 ∈ T.leafSet ∧ T.leafSet.card = 14 ∧ T.nonleaves.card = 2 := by
  decide +kernel

/-- Three `K_8` cliques joined in a chain by bridges `(3, 8)` and `(9, 16)` on 24 vertices
(diameter 5; the deterministic search takes E1 moves (8, 9) and (16, 17)). -/
def chain3K8 : AdjMatrix 24 where
  adj u v :=
    if u = v then false
    else decide ((u.val < 8 ∧ v.val < 8) ∨
      (8 ≤ u.val ∧ u.val < 16 ∧ 8 ≤ v.val ∧ v.val < 16) ∨
      (16 ≤ u.val ∧ 16 ≤ v.val) ∨
      (u.val = 3 ∧ v.val = 8) ∨ (u.val = 8 ∧ v.val = 3) ∨
      (u.val = 9 ∧ v.val = 16) ∨ (u.val = 16 ∧ v.val = 9))
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']; grind
  loopless v := by simp

end ManyLeaves
