module

public import ManyLeaves.TreeOutput
public import ManyLeaves.Table

@[expose] public section
open SimpleGraph Finset
namespace ManyLeaves

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Linear scan over remaining vertices maintaining the maximum-degree vertex seen so far,
charging `n` adjacency queries per vertex to compute its degree. -/
def maxDegreeRootAux (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    List V → V → ℕ → ℕ → V × ℕ
  | [], best, _, steps => (best, steps)
  | v :: vs, best, bestDeg, steps =>
    let dv := G.degree v
    if bestDeg < dv then maxDegreeRootAux G n vs v dv (steps + n)
    else maxDegreeRootAux G n vs best bestDeg (steps + n)

/-- Deterministic maximum-degree root search over `vs`. -/
def maxDegreeRoot (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (default : V) : V × ℕ :=
  match vs with
  | [] => (default, 0)
  | v :: rest => maxDegreeRootAux G vs.length rest v (G.degree v) vs.length

omit [DecidableEq V] in
private theorem maxDegreeRootAux_spec (n : ℕ) (ws : List V) (best : V) (steps : ℕ) :
    G.degree best ≤ G.degree (maxDegreeRootAux G n ws best (G.degree best) steps).1 ∧
      (∀ v ∈ ws, G.degree v ≤ G.degree (maxDegreeRootAux G n ws best (G.degree best) steps).1) ∧
      (maxDegreeRootAux G n ws best (G.degree best) steps).2 = steps + ws.length * n := by
  induction ws generalizing best steps with
  | nil => exact ⟨le_rfl, by simp, by simp [maxDegreeRootAux]⟩
  | cons v ws ih =>
    by_cases h : G.degree best < G.degree v
    · have step : maxDegreeRootAux G n (v :: ws) best (G.degree best) steps =
          maxDegreeRootAux G n ws v (G.degree v) (steps + n) := ite_eq_left h
      rw [step]
      have ⟨hbest, hall, hsteps⟩ := ih v (steps + n)
      exact ⟨h.le.trans hbest, List.forall_mem_cons.mpr ⟨hbest, hall⟩, by
        rw [hsteps, List.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩
    · have step : maxDegreeRootAux G n (v :: ws) best (G.degree best) steps =
          maxDegreeRootAux G n ws best (G.degree best) (steps + n) := ite_eq_right h
      rw [step]
      have ⟨hbest, hall, hsteps⟩ := ih best (steps + n)
      exact ⟨hbest, List.forall_mem_cons.mpr ⟨(le_of_not_gt h).trans hbest, hall⟩, by
        rw [hsteps, List.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩

omit [DecidableEq V] in
theorem maxDegreeRoot_spec {vs : List V} (hne : vs ≠ []) (default : V) :
    let res := maxDegreeRoot G vs default
    (∀ v ∈ vs, G.degree v ≤ G.degree res.1) ∧ res.2 = vs.length ^ 2 := by
  cases vs with
  | nil => exact (hne rfl).elim
  | cons v rest =>
    unfold maxDegreeRoot
    dsimp only
    obtain ⟨hv, hall, hsteps⟩ := maxDegreeRootAux_spec (G := G) (v :: rest).length rest v (v :: rest).length
    exact ⟨List.forall_mem_cons.mpr ⟨hv, hall⟩, by rw [hsteps]; simp [Nat.pow_two]; ring⟩

/-- Run stages `0, 1, ..., k` sequentially from the initial root core `{r}`. -/
def runStages (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (d : ℕ) (r : V) :
    ℕ → StageRun V
  | 0 => runStage G vs d 0 (vs.length + 1) ⟨{r}, [r]⟩
  | k + 1 =>
    let prev := runStages G vs d r k
    let cur := runStage G vs d (k + 1) (vs.length + 1) prev.state
    ⟨cur.state, prev.scans + cur.scans, prev.steps + cur.steps, prev.parents⟩

theorem runStages_spec {vs : List V} (hv : ∀ v, v ∈ vs) (hlen : vs.length = Fintype.card V)
    {d : ℕ} (hd : 7 ≤ d) (hmin : ∀ v, d ≤ G.degree v) (r : V) (k : ℕ) :
    let out := runStages G vs d r k
    History G r out.state ∧
      StageResult G r d 0 {r} (runStages G vs d r 0).state.core ∧
      (∀ i, i + 1 ≤ k →
        StageResult G r d (i + 1) (runStages G vs d r i).state.core
          (runStages G vs d r (i + 1)).state.core) ∧
      out.scans + (covered G {r}).card ≤ (covered G out.state.core).card + (k + 1) ∧
      out.state.order.length + 3 * (covered G {r}).card ≤
        1 + 3 * (covered G out.state.core).card ∧
      out.steps ≤ out.scans * (scanCostBound vs.length + 3) := by
  induction k with
  | zero =>
    have hf : Fintype.card V - (covered G ({r} : Finset V)).card < vs.length + 1 := by omega
    obtain ⟨hh, hsr, hscans, hord, hsteps⟩ :=
      runStage_spec (G := G) (r := r) (S := ⟨{r}, [r]⟩) hv hd hmin History.start hf
    refine ⟨hh, hsr, fun i hi => by omega, hscans, ?_, hsteps⟩
    simpa [runStages] using hord
  | succ k ih =>
    obtain ⟨hhk, h0, hprev, hscansk, hordk, hstepsk⟩ := ih
    have hf : Fintype.card V - (covered G (runStages G vs d r k).state.core).card <
        vs.length + 1 := by omega
    obtain ⟨hh', hsr', hscans', hord', hsteps'⟩ :=
      runStage_spec (G := G) (r := r) (i := k + 1) hv hd hmin hhk hf
    simp only [runStages]
    refine ⟨hh', h0, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · subst hik
        exact hsr'
      · exact hprev i (by omega)
    · omega
    · omega
    · rw [Nat.add_mul]
      omega

theorem runStages_parents {vs : List V} (hv : ∀ v, v ∈ vs)
    (hlen : vs.length = Fintype.card V) {d : ℕ} (hd : 7 ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) (r : V) (k : ℕ) :
    let B := covered G (runStages G vs d r 0).state.core
    (runStages G vs d r k).parents = witnessEdges G vs B ∧
      B ⊆ covered G (runStages G vs d r k).state.core := by
  induction k with
  | zero =>
    exact ⟨runStage_zero_parents hv hd hmin _ _ (by rw [hlen]; omega), Subset.rfl⟩
  | succ k ih =>
    have hs := (runStages_spec hv hlen hd hmin r (k+1)).2.2.1 k le_rfl
    exact ⟨ih.1, ih.2.trans (covered_mono hs.grows)⟩

/-- Complete output of the executable spanning-tree construction, including
separate cost accounting for initialization, stage search, tree replay, and final attachment. -/
structure AlgorithmOutput (V : Type*) where
  root : V
  edges : Finset (V × V)
  scans : ℕ
  rootSteps : ℕ
  stageSteps : ℕ
  replaySteps : ℕ
  attachSteps : ℕ

def AlgorithmOutput.totalSteps {V : Type*} (out : AlgorithmOutput V) : ℕ :=
  out.rootSteps + out.stageSteps + out.replaySteps + out.attachSteps

/-- Executable spanning-tree construction following Jahanbekam's multi-stage algorithm:
1. Choose a maximum-degree root `r`.
2. Run stages `0, ..., I_δ` via deterministic move search (`E1`, `E2`, and at stage 0, `E3`).
3. Replay the recorded expansion sequence to build the partial tree.
4. Attach remaining outside vertices using the neighbors recorded at the end of stage zero. -/
def constructManyLeavesTree (G : SimpleGraph V) [DecidableRel G.Adj]
    (vs : List V) (default : V) (d : ℕ) : AlgorithmOutput V :=
  let n := vs.length
  let rootRes := maxDegreeRoot G vs default
  let r := rootRes.1
  let stageOut := runStages G vs d r (lastStage d)
  let replayRes := replayCosted G n r stageOut.state.order
  let finalRes := attachFromWitnesses replayRes.1 stageOut.parents
  { root := r
    edges := finalRes.1.edges
    scans := stageOut.scans
    rootSteps := rootRes.2
    stageSteps := stageOut.steps
    replaySteps := replayRes.2
    attachSteps := finalRes.2 }

private theorem poly_bound {n : ℕ} (hn : 8 ≤ n) :
    5 * n ^ 4 + 6 * n ^ 3 + 6 * n ^ 2 + 4 * n ≤ 6 * n ^ 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  ring_nf
  omega

/-- Output correctness and polynomial query-cost bound for `constructManyLeavesTree`. -/
theorem constructManyLeavesTree_spec {vs : List V} (hv : ∀ v, v ∈ vs)
    (hlen : vs.length = Fintype.card V) (default : V) {d : ℕ} (hd : 7 ≤ d)
    (hG : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    let out := constructManyLeavesTree G vs default d
    let n := Fintype.card V
    (∀ v, G.degree v ≤ G.degree out.root) ∧
      SpanningTreeWithLeaves G out.edges (fun l => eta d (lastStage d) * n ≤ (l : ℚ)) ∧
      out.rootSteps = n ^ 2 ∧
      out.scans + d ≤ n + lastStage d ∧
      out.scans ≤ n ∧
      out.stageSteps ≤ out.scans * (scanCostBound n + 3) ∧
      out.replaySteps ≤ 3 * n ^ 2 ∧
      out.attachSteps ≤ n ∧
      out.totalSteps ≤ 5 * n ^ 4 + 6 * n ^ 3 + 6 * n ^ 2 + 4 * n ∧
      out.totalSteps ≤ 6 * n ^ 4 := by
  have hne : vs ≠ [] := by
    intro h
    obtain ⟨v⟩ := hG.nonempty
    exact List.not_mem_nil (h ▸ hv v)
  obtain ⟨hmaxdeg, hrootSteps⟩ := maxDegreeRoot_spec (G := G) hne default
  set r := (maxDegreeRoot G vs default).1
  obtain ⟨hh, h0, hnext, hscans, hord, hstageSteps⟩ :=
    runStages_spec (G := G) hv hlen hd hmin r (lastStage d)
  obtain ⟨dom, hbound⟩ := certified_stages (by omega : 3 ≤ d) hG hmin r
    (fun i => (runStages G vs d r i).state.core) h0 hnext
  obtain ⟨hTvalid, hTseen, hTtail⟩ := hh.replay_spec
  let B := covered G (runStages G vs d r 0).state.core
  set st := runStages G vs d r (lastStage d)
  let T := replay G r st.state.order
  have ⟨hcache,hsub⟩ := runStages_parents hv hlen hd hmin r (lastStage d)
  have domB : ∀ w, w ∈ covered G B := stage_zero_covers_twice h0.core h0.exhausted hG
  have sub : B ⊆ T.seen := hTseen.symm ▸ hsub
  obtain ⟨hle, htree, hleaves⟩ := attachParents_spec hTvalid hTseen hTtail hh.core.root_mem _
    (fun _ hw => finalParent_spec_of_subset hv r sub domB hw)
  let n := Fintype.card V
  have hcov_r : d + 1 ≤ (covered G {r}).card := by simp [hmin r]
  have hcov_end := card_le_univ (covered G st.state.core)
  have hn8 : 8 ≤ n := lt_of_le_of_lt (hd.trans (hmin r)) (G.degree_lt_card_verts r)
  have hlast_le : lastStage d ≤ d := by unfold lastStage; omega
  have hscans_stage : st.scans + d ≤ n + lastStage d := by dsimp [n]; omega
  have hscans_le_n : st.scans ≤ n := by omega
  have hord_le : st.state.order.length ≤ 3 * n := by dsimp [n]; omega
  have hreplay_le : (replayCosted G vs.length r st.state.order).2 ≤ 3 * n ^ 2 := by
    rw [replayCosted_snd, hlen]
    simpa only [sq, Nat.mul_assoc] using Nat.mul_le_mul_right n hord_le
  have hattach_le : st.parents.card ≤ n := by
    rw [hcache]
    exact (witnessEdges_card_le ..).trans_eq hlen
  rw [hlen] at hstageSteps hrootSteps
  have hstage_poly := hstageSteps.trans (Nat.mul_le_mul_right _ hscans_le_n)
  have htotal_poly : (constructManyLeavesTree G vs default d).totalSteps ≤
      5 * n ^ 4 + 6 * n ^ 3 + 6 * n ^ 2 + 4 * n := by
    change (maxDegreeRoot G vs default).2 + st.steps +
      (replayCosted G vs.length r st.state.order).2 + st.parents.card ≤ _
    change st.steps ≤ n * (scanCostBound n + 3) at hstage_poly
    change (maxDegreeRoot G vs default).2 = n ^ 2 at hrootSteps
    unfold scanCostBound at hstage_poly
    nlinarith only [hstage_poly, hrootSteps, hreplay_le, hattach_le]
  have hedges_eq : (constructManyLeavesTree G vs default d).edges =
      (T.add (univ \ T.seen) (finalParent G vs r B)).edges := by
    unfold constructManyLeavesTree
    dsimp only
    rw [replayCosted_fst, hcache, attachFromWitnesses_eq hv _ r sub domB]
  refine ⟨fun v => hmaxdeg v (hv v), ?_, hrootSteps, hscans_stage, hscans_le_n,
    hstageSteps, hreplay_le, hattach_le, htotal_poly, htotal_poly.trans (poly_bound hn8)⟩
  rw [hedges_eq]
  refine ⟨hle, toSubgraph.isSpanning _ hle,
    ((G.toSubgraph (outputGraph _) hle).spanningCoeEquivCoeOfSpanning
      (toSubgraph.isSpanning _ hle)).isTree_iff.mp htree, hbound.trans hleaves⟩

/-- A finite simple graph on `Fin n` represented by a symmetric, irreflexive
Boolean adjacency matrix. -/
structure AdjMatrix (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

def AdjMatrix.toSimpleGraph {n : ℕ} (M : AdjMatrix n) : SimpleGraph (Fin n) where
  Adj u v := M.adj u v = true
  symm := ⟨fun _ _ h => by rwa [M.symm]⟩
  loopless := ⟨fun v h => by rw [M.loopless] at h; exact Bool.false_ne_true h⟩

instance {n : ℕ} (M : AdjMatrix n) : DecidableRel M.toSimpleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (M.adj u v = true))

/-- Executable spanning-tree algorithm specialized to graphs on `Fin n`. -/
def constructTreeFin {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) : AlgorithmOutput (Fin n) :=
  constructManyLeavesTree G (List.finRange n) ⟨0, hn⟩ d

/-- Executable spanning-tree algorithm specialized to an explicit Boolean adjacency matrix. -/
def constructTreeMatrix {n : ℕ} (hn : 0 < n) (M : AdjMatrix n) (d : ℕ) :
    AlgorithmOutput (Fin n) :=
  constructTreeFin hn M.toSimpleGraph d

/-- Correctness and `O(n^4)` query-cost bound on `Fin n` for any minimum degree bound `d ≥ 7`. -/
theorem constructTreeFin_spec {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 7 ≤ d) (hG : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    let out := constructTreeFin hn G d
    (∀ v, G.degree v ≤ G.degree out.root) ∧
      SpanningTreeWithLeaves G out.edges (fun l => eta d (lastStage d) * n ≤ (l : ℚ)) ∧
      out.scans ≤ n ∧
      out.totalSteps ≤ 6 * n ^ 4 := by
  have h := constructManyLeavesTree_spec (G := G) (vs := List.finRange n)
    List.mem_finRange (by simp) ⟨0, hn⟩ hd hG hmin
  rw [Fintype.card_fin] at h
  obtain ⟨root, tree, _, _, scans, _, _, _, _, steps⟩ := h
  exact ⟨root, tree, scans, steps⟩

/-- Correctness and `O(n^4)` query-cost bound for the Boolean adjacency-matrix entry point. -/
theorem constructTreeMatrix_spec {n : ℕ} (hn : 0 < n) (M : AdjMatrix n)
    {d : ℕ} (hd : 7 ≤ d) (hG : M.toSimpleGraph.Connected)
    (hmin : ∀ v, d ≤ M.toSimpleGraph.degree v) :
    let out := constructTreeMatrix hn M d
    (∀ v, M.toSimpleGraph.degree v ≤ M.toSimpleGraph.degree out.root) ∧
      SpanningTreeWithLeaves M.toSimpleGraph out.edges (fun l => eta d (lastStage d) * n ≤ (l : ℚ)) ∧
      out.scans ≤ n ∧
      out.totalSteps ≤ 6 * n ^ 4 :=
  constructTreeFin_spec hn M.toSimpleGraph hd hG hmin

/-- Constructive, query-costed version of Theorem 1 (minimum degree at least 7) on `Fin n`. -/
theorem degree_seven_algorithm_spec {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) (hmin : ∀ v, 7 ≤ G.degree v) :
    let out := constructTreeFin hn G 7
    SpanningTreeWithLeaves G out.edges (fun l => 25200 * n ≤ 46189 * l) ∧
      out.totalSteps ≤ 6 * n ^ 4 := by
  obtain ⟨_, ⟨hle, hspan, htree, hbound⟩, _, hsteps⟩ :=
    constructTreeFin_spec hn G (by decide : 7 ≤ 7) hG hmin
  refine ⟨⟨hle, hspan, htree, ?_⟩, hsteps⟩
  exact (degree_seven_bound_iff ..).mp hbound

/-- Constructive, query-costed version of Theorem 1 for a Boolean adjacency matrix. -/
theorem degree_seven_matrix_spec {n : ℕ} (hn : 0 < n) (M : AdjMatrix n)
    (hG : M.toSimpleGraph.Connected) (hmin : ∀ v, 7 ≤ M.toSimpleGraph.degree v) :
    let out := constructTreeMatrix hn M 7
    (∀ v, M.toSimpleGraph.degree v ≤ M.toSimpleGraph.degree out.root) ∧
      SpanningTreeWithLeaves M.toSimpleGraph out.edges (fun l => 25200 * n ≤ 46189 * l) ∧
      out.scans ≤ n ∧
      out.totalSteps ≤ 6 * n ^ 4 := by
  obtain ⟨hroot, ⟨hle, hspan, htree, hbound⟩, hscans, hsteps⟩ :=
    constructTreeMatrix_spec hn M (by decide : 7 ≤ 7) hG hmin
  refine ⟨hroot, ⟨hle, hspan, htree, ?_⟩, hscans, hsteps⟩
  exact (degree_seven_bound_iff ..).mp hbound

end ManyLeaves
