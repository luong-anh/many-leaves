module

public import ManyLeaves.StageStatements
public import ManyLeaves.Extremal
import Mathlib.Algebra.BigOperators.Intervals

public section
open SimpleGraph Finset
namespace ManyLeaves.Paper

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The executable returns one of the allowed Section 2 outputs. -/
theorem executable_isOutput {vs : List V} (hv : ∀ v, v ∈ vs)
    (hlen : vs.length = Fintype.card V) (default : V) {d : ℕ} (hd : 7 ≤ d)
    (hG : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    IsOutput G d (constructManyLeavesTree G vs default d).edges := by
  let r := (maxDegreeRoot G vs default).1
  let s := fun i => (runStages G vs d r i).state
  let B := covered G (s 0).core
  let T := tree G r (s (lastStage d))
  let p := finalParent G vs r B
  have run := executable_trace hv hlen default hd hmin
  have ⟨cache, grow⟩ := runStages_parents hv hlen hd hmin r (lastStage d)
  have spec := runStages_spec hv hlen hd hmin r (lastStage d)
  have dom : ∀ w, w ∈ covered G B :=
    stage_zero_covers_twice spec.2.1.core spec.2.1.exhausted hG
  have sub : B ⊆ T.seen := spec.1.replay_spec.2.1.symm ▸ grow
  refine ⟨r, s, p, run, ?_, ?_⟩
  · intro w hw
    have hout := (mem_sdiff.mp hw).2
    obtain ⟨hs, ha⟩ := finalParent_spec_of_subset hv r sub dom hw
    exact ⟨spec.1.neighbor_outside_is_leaf hs hout ha, ha⟩
  · unfold constructManyLeavesTree
    dsimp only
    rw [replayCosted_fst, cache, attachFromWitnesses_eq hv _ r sub dom]

/-- The adjacent-stage implementation satisfies the displayed sum recurrence
in Theorem 7, with the printed index range and rational denominator. -/
theorem coefficient_recurrence {d : ℕ} (hd : 7 ≤ d) :
    eta d 0 = 1 / (1 + 3 / ((d : ℚ) - 2) + c d 0) ∧
    ∀ i, 1 ≤ i → i ≤ lastStage d →
      eta d i = (1 + (kappa d 1 - 3 / ((d : ℚ) - 2)) * eta d 0 +
        ∑ j ∈ Ico 1 i, (kappa d (j+1) - kappa d j) * eta d j) / (1 + c d i + kappa d i) := by
  have hk : kappa d 0 = 3 / ((d : ℚ) - 2) := by
    rw [kappa, Nat.cast_sub (by omega : 2 ≤ d)]
    rfl
  refine ⟨by rw [eta, hk, add_right_comm], ?_⟩
  rintro (_ | i) hi _
  · omega
  rw [eta_paper_recurrence, sum_Ico_eq_sum_range, ← hk]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1, Nat.add_assoc]

/-- **Theorem 7** (`thm:main`). Every complete run of Section 2 gives the specified
spanning tree bound. The proof follows the stage induction on actual leaves. -/
theorem theorem7 {n d : ℕ} (hd : 7 ≤ d) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    (∃ edges, IsOutput G d edges) ∧
    ∀ edges, IsOutput G d edges →
      SpanningTreeWithLeaves G edges (fun l => eta d (lastStage d) * n ≤ (l : ℚ)) := by sorry

/-- **Theorem 7** (`thm:main`), in the uniform extremal notation. -/
theorem theorem7_extremal {n d : ℕ} (hd : 7 ≤ d) (hn : d < n) :
    eta d (lastStage d) * n ≤ (guaranteedLeaves n d : ℚ) := by sorry

/-- Matrix encoding of a graph with decidable adjacency. -/
def toMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : AdjMatrix n where
  adj u v := decide (G.Adj u v)
  symm u v := by
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have hn : ¬ G.Adj v u := fun hv => h hv.symm
      simp [h, hn]
  loopless v := by simp

@[simp]
theorem toMatrix_graph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (toMatrix G).toSimpleGraph = G := by
  ext u v
  simp [toMatrix, AdjMatrix.toSimpleGraph]

/-- Matrix conversion preserves the degree computed from adjacency. -/
theorem toMatrix_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (toMatrix G).toSimpleGraph.degree v = G.degree v := by
  rw [← G.ncard_neighborSet, ← (toMatrix G).toSimpleGraph.ncard_neighborSet, toMatrix_graph]

/-- Reading the row-major bits at a fixed order recovers the adjacency matrix. -/
theorem bits_injective (n : ℕ) : Function.Injective (@AdjMatrix.bits n) := by
  intro A B h
  have rows (xs : List (Fin n))
      (eq : xs.flatMap (fun u => (List.finRange n).map (A.adj u)) =
        xs.flatMap (fun u => (List.finRange n).map (B.adj u))) :
      ∀ u ∈ xs, A.adj u = B.adj u := by
    induction xs with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons] at eq
      have row : (List.finRange n).map (A.adj u) = (List.finRange n).map (B.adj u) := by
        have htake := congrArg (List.take n) eq
        rwa [List.take_append_of_le_length (by simp), List.take_append_of_le_length (by simp),
          List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at htake
      have tail : us.flatMap (fun u => (List.finRange n).map (A.adj u)) =
          us.flatMap (fun u => (List.finRange n).map (B.adj u)) := by
        rw [row] at eq
        exact List.append_cancel_left eq
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · funext w
        have hm : w.val < ((List.finRange n).map (A.adj v)).length := by simp
        have he := List.getElem_of_eq row (i := w.val) hm
        simpa [List.getElem_map, List.getElem_finRange] using he
      · exact ih tail v hv
  have adj : A.adj = B.adj := funext fun u => rows _ h u (List.mem_finRange u)
  cases A
  cases B
  simpa only [AdjMatrix.mk.injEq] using adj

/-- The unary prefix identifies the order and the fixed-order bits identify the graph. -/
theorem encodeMatrix_injective : Function.Injective encodeMatrix := by
  rintro ⟨n, A⟩ ⟨m, B⟩ eq
  have nm : n = m := by
    have orderEq := congrArg (fun bits : List Bool => (bits.takeWhile id).length) eq
    simpa [encodeMatrix] using orderEq
  subst m
  have bits : A.bits = B.bits := by
    have eq' := List.append_cancel_left eq
    exact List.cons.inj eq' |>.2
  congr
  exact bits_injective n bits

/-- The general executable with the minimum degree bound supplied in the input. -/
def stagedTreeBits (input : ℕ × MatrixInput) : List Bool :=
  if hn : 0 < input.2.1 then
    (toMatrix (outputGraph (constructTreeMatrix hn input.2.2 input.1).edges)).bits
  else []

/-- The degree is prefixed in unary with a separator, followed by the matrix encoding. -/
def encodeStageInput (input : ℕ × MatrixInput) : List Bool :=
  List.replicate input.1 true ++ false :: encodeMatrix input.2

/-- The function computed in Theorem 1. -/
def degreeSevenTreeBits (input : MatrixInput) : List Bool := stagedTreeBits (7, input)

/-- **Remark 11** (`rem:cost`), for a uniform machine with the degree bound
included in its input. -/
theorem remark11_polynomial : PolynomialTime encodeStageInput id stagedTreeBits := by sorry

/-- **Theorem 1** (`thm:7`). The executable degree-seven specialization has a
uniform polynomial-time implementation on encoded adjacency matrices. -/
theorem theorem1_polynomial :
    PolynomialTime encodeMatrix id degreeSevenTreeBits := by sorry

/-- **Theorem 1** (`thm:7`), correctness in the input and output matrix representation. -/
theorem theorem1_output {n : ℕ} (G : AdjMatrix n)
    (hc : G.toSimpleGraph.Connected) (hmin : ∀ v, 7 ≤ G.toSimpleGraph.degree v) :
    ∃ T : AdjMatrix n, degreeSevenTreeBits ⟨n, G⟩ = T.bits ∧
      T.toSimpleGraph ≤ G.toSimpleGraph ∧ T.toSimpleGraph.IsTree ∧
      25200 * n ≤ 46189 * (univ.filter fun v => T.toSimpleGraph.degree v = 1).card := by
  have hn : 0 < n := by
    obtain ⟨v⟩ := hc.nonempty
    exact Nat.zero_lt_of_lt v.isLt
  let F := outputGraph (constructTreeMatrix hn G 7).edges
  obtain ⟨_, ⟨hFG, hs, ht, hl⟩, _, _⟩ := degree_seven_matrix_spec hn G hc hmin
  refine ⟨toMatrix F, by simp [degreeSevenTreeBits, stagedTreeBits, hn, F], by simpa using hFG,
    ?_, ?_⟩
  · rw [toMatrix_graph]
    exact ((G.toSimpleGraph.toSubgraph F hFG).spanningCoeEquivCoeOfSpanning hs).isTree_iff.mpr ht
  · have hcard : (univ.filter fun v => (toMatrix F).toSimpleGraph.degree v = 1).card =
        (leaves (G.toSimpleGraph.toSubgraph F hFG)).card := by
      congr 1
      ext v
      simp [toMatrix_degree, leaves, G.toSimpleGraph.degree_toSubgraph F hFG]
    rw [hcard]
    exact hl

/-- **Theorem 1** (`thm:7`), including the strict decimal comparison. -/
theorem theorem1_extremal {n : ℕ} (hn : 7 < n) :
    (25200 / 46189 : ℚ) * n ≤ (guaranteedLeaves n 7 : ℚ) ∧
    (5455 / 10000 : ℚ) * n < (25200 / 46189 : ℚ) * n := by sorry

/-- **Corollary 8** (`cor:seven`). The complete degree-seven specialization. -/
theorem corollary8 :
    aDelta 7 = 5 ∧ lastStage 7 = 3 ∧
    [beta 7 0, beta 7 1, beta 7 2, beta 7 3] = [2, 2, 1, 1] ∧
    [c 7 0, c 7 1, c 7 2, c 7 3] = [2/3, 1/2, 1/5, 1/6] ∧
    eta 7 0 = 15/34 ∧ eta 7 1 = 105/221 ∧ eta 7 2 = 2625/4862 ∧
    eta 7 3 = 25200/46189 ∧ (5455/10000 : ℚ) < eta 7 3 := by decide +kernel

/-- **Corollary 9** (`cor:table`). The exact recurrence ratio is a lower bound on
the extremal ratio. The printed columns give four-decimal rounded values. -/
theorem corollary9 (i : Fin 19) {n : ℕ} (hn : i.val + 7 < n) :
    let d := i.val + 7
    let bound := eta d (lastStage d)
    bound ≤ (guaranteedLeaves n d : ℚ) / n ∧ (11 / 21 : ℚ) < bound ∧
    RoundsTo bound printedTable[i] ∧ RoundsTo (((d : ℚ) - 2) / (d + 1)) conjectureTable[i] :=
  by sorry

/-- Degree-seven comparison table (`intro:seven-table`), including the Linial slope. -/
theorem degreeSevenTable {n : ℕ} (hn : 7 < n) :
    (5238 / 10000 : ℚ) < 11 / 21 ∧ (11 / 21 : ℚ) < 25200 / 46189 ∧
    (5455 / 10000 : ℚ) < (guaranteedLeaves n 7 : ℚ) / n ∧
    ((7 : ℚ) - 2) / (7 + 1) = 5 / 8 := by sorry

/-- Abstract comparison (`intro:all-improve`). The exact recurrence improves the inherited
coefficient at every degree at least seven. -/
theorem improvesInherited {d : ℕ} (hd : 7 ≤ d) :
    (11 / 21 : ℚ) < eta d (lastStage d) := eta_improves_inherited hd

/-- The three rounded values printed in the abstract. -/
theorem abstractValues :
    RoundsTo (eta 8 (lastStage 8)) 5850 ∧ RoundsTo (eta 9 (lastStage 9)) 6151 ∧
    RoundsTo (eta 10 (lastStage 10)) 6413 := by decide +kernel

/-- **Remark 10** (`rem:eight`). Exact coefficient for minimum degree eight. -/
theorem remark10_eight : eta 8 (lastStage 8) = 399 / 682 := degree_eight_fraction

/-- **Remark 10** (`rem:small`). The recurrence is a valid guarantee in degrees three through six. -/
theorem remark10_small {n d : ℕ} (hd : 3 ≤ d) (_h6 : d ≤ 6) (hn : d < n) :
    eta d (lastStage d) * n ≤ (guaranteedLeaves n d : ℚ) :=
  general_guaranteedLeaves hd hn

/-- **Remark 10** (`rem:small`), in terms of the stage algorithm through degree six. -/
theorem remark10_small_run {n d : ℕ} (hd : 3 ≤ d) (h6 : d ≤ 6)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected)
    (hmin : ∀ v, d ≤ G.degree v) :
    (∃ edges, IsOutput G d edges) ∧
    ∀ edges, IsOutput G d edges →
      SpanningTreeWithLeaves G edges (fun l => eta d (lastStage d) * n ≤ (l : ℚ)) :=
  by sorry

/-- **Remark 10** (`rem:small-compare`). The recurrence coefficients are strictly
below the leading coefficients in the historical guarantees. -/
theorem remark10_comparison :
    eta 3 (lastStage 3) < 1/4 ∧ eta 4 (lastStage 4) < 2/5 ∧
    eta 5 (lastStage 5) < 1/2 ∧ eta 6 (lastStage 6) < 11/21 := small_degree_comparison

end ManyLeaves.Paper
