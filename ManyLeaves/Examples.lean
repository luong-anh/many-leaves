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

private theorem completeMatrix_graph (n : ℕ) : (completeMatrix n).toSimpleGraph = completeGraph (Fin n) := by
  ext
  simp [completeMatrix, AdjMatrix.toSimpleGraph]

theorem completeMatrix_connected {n : ℕ} (hn : 0 < n) : (completeMatrix n).toSimpleGraph.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [completeMatrix_graph]
  exact connected_top

theorem completeMatrix_degree {n : ℕ} (v : Fin n) :
    (completeMatrix n).toSimpleGraph.degree v = n - 1 := by
  simp_rw [degree, neighborFinset_eq_filter]
  simp [completeMatrix, AdjMatrix.toSimpleGraph, filter_ne, card_erase_of_mem]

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
  have spec := degree_seven_matrix_spec (Nat.zero_lt_succ 7) (completeMatrix 8)
    (completeMatrix_connected (by decide)) (fun v => by simp [completeMatrix_degree])
  let G := (completeMatrix 8).toSimpleGraph
  let vs := List.finRange 8
  let start : SearchState (Fin 8) := ⟨{0}, [0]⟩
  have root : (maxDegreeRoot G vs ⟨0, Nat.zero_lt_succ 7⟩).1 = 0 := by decide +kernel
  have covered_all : covered G start.core = univ := by decide +kernel
  have stopped (i : ℕ) : (findMoveCosted G vs 7 i start.core).1 = none := by
    rw [findMoveCosted_none_iff List.mem_finRange]
    intro m
    have empty (v) : G.neighborFinset v \ univ = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_univ _)
    cases m <;> simp [Move.Legal, freshNeighbors, covered_all, empty]
  have stage (i : ℕ) :
      let st := runStage G vs 7 i 9 start
      st.state = start ∧ st.scans = 1 := by
    simp [runStage, findMoveWithParents_fst (vs := vs) List.mem_finRange, stopped]
  have stages (i : ℕ) :
      let st := runStages G vs 7 0 i
      st.state = start ∧ st.scans = i + 1 := by
    induction i with
    | zero => exact stage 0
    | succ i ih =>
      simp only [runStages, ih.1, ih.2]
      exact ⟨(stage _).1, congrArg (i + 1 + ·) (stage _).2⟩
  have seen : (replay G 0 [0]).seen = univ := by decide +kernel
  dsimp only [G, vs] at root stages seen
  have edges : (constructTreeMatrix (Nat.zero_lt_succ 7) (completeMatrix 8) 7).edges =
      (replay G 0 [0]).edges := by
    dsimp only [constructTreeMatrix, constructTreeFin, constructManyLeavesTree]
    rw [root, replayCosted_fst, (stages _).1]
    simp [G, start, attachFromWitnesses, seen]
  dsimp only at spec ⊢
  refine ⟨root, ?_, ?_, ?_, spec.2.1, spec.2.2.2⟩
  · dsimp only [constructTreeMatrix, constructTreeFin, constructManyLeavesTree]
    rw [root, (stages _).2]; decide
  all_goals rw [edges]; decide +kernel

/-- A bridge connects the graph if its endpoints together dominate all vertices. -/
private theorem connected_of_dominating_edge {V : Type*} {G : SimpleGraph V} {a b : V}
    (bridge : G.Adj a b) (covers : ∀ v, v = a ∨ G.Adj a v ∨ G.Adj b v) : G.Connected := by
  apply (connected_iff_exists_forall_reachable (G := G)).mpr
  refine ⟨a, fun v => ?_⟩
  rcases covers v with rfl | ha | hb
  · exact .refl _
  · exact ha.reachable
  · exact bridge.reachable.trans hb.reachable

/-- The 7-regular prism graph `K_7 □ K_2` on 14 vertices. -/
def prismK7 : AdjMatrix 14 where
  adj u v :=
    if u = v then false
    else decide ((u.val < 7 ∧ v.val < 7) ∨ (7 ≤ u.val ∧ 7 ≤ v.val) ∨
      u.val + 7 = v.val ∨ v.val + 7 = u.val)
  symm u v := by
    by_cases h : u = v <;> simp_all
    grind
  loopless v := by simp

theorem prismK7_connected : prismK7.toSimpleGraph.Connected :=
  connected_of_dominating_edge (a := 0) (b := 7) (by decide) (by decide +kernel)

theorem prismK7_min_degree (v : Fin 14) : 7 ≤ prismK7.toSimpleGraph.degree v := by
  revert v
  decide +kernel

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
    by_cases h : u = v <;> simp_all
    grind
  loopless v := by simp

theorem barbellShifted_connected : barbellShifted.toSimpleGraph.Connected :=
  connected_of_dominating_edge (a := 3) (b := 11) (by decide) (by decide +kernel)

theorem barbellShifted_min_degree (v : Fin 16) : 7 ≤ barbellShifted.toSimpleGraph.degree v := by
  revert v
  decide +kernel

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
    by_cases h : u = v <;> simp_all
    grind
  loopless v := by simp

end ManyLeaves
