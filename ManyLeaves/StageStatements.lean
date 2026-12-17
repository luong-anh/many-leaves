module

public import ManyLeaves.PaperStages

@[expose] public section
open Finset SimpleGraph
namespace ManyLeaves.Paper

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Stage parameters as integer ceilings of the paper's rational expressions. -/
theorem parameter_ceilings {d i : ℕ} (hd : 3 ≤ d) (hi : i ≤ lastStage d) :
    (aDelta d : ℤ) = ⌈(2 * (d : ℚ) - 1) / 3⌉ ∧
    (lastStage d : ℤ) = ⌈(2 * (d : ℚ) - 7) / 3⌉ ∧
    (beta d i : ℤ) = ⌈(2 * (d : ℚ) - 4 - 3 * i) / 6⌉ := by
  have ceil3 (x : ℤ) : ⌈(x : ℚ) / 3⌉ = -((-x) / 3) := Rat.ceil_intCast_div_natCast x 3
  have ceil6 (x : ℤ) : ⌈(x : ℚ) / 6⌉ = -((-x) / 6) := Rat.ceil_intCast_div_natCast x 6
  have h₁ := ceil3 (2 * (d : ℤ) - 1)
  have h₂ := ceil3 (2 * (d : ℤ) - 7)
  have h₃ := ceil6 (2 * (d : ℤ) - 4 - 3 * i)
  push_cast at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  unfold lastStage beta aDelta at *
  omega

/-- The E1, E2 and E3 predicates on the actual leaves and outside neighbors before a move. -/
def Available (G : SimpleGraph V) [DecidableRel G.Adj] (T : PartialTree V) (d i : ℕ) :
    Move V → Prop
  | .e1 l w => l ∈ T.leafSet ∧ w ∈ nz G T l ∧ aDelta d - i ≤ (nz G T w).card
  | .e2 l => l ∈ T.leafSet ∧ beta d i + 1 ≤ (nz G T l).card
  | .e3 l u w => i = 0 ∧ l ∈ T.leafSet ∧ G.Adj l u ∧ G.Adj u w ∧
      w ∈ outside T ∧ ∀ v ∈ T.seen, ¬ G.Adj v w

/-- On the valid stage range the paper's signed denominator formulas agree with
the natural-number parameters, and both denominators are positive. -/
theorem coefficient_denominators {d i : ℕ} (hd : 3 ≤ d) (hi : i ≤ lastStage d) :
    (outsideCap d i : ℚ) = (aDelta d : ℚ) - i - 1 ∧
    ((d - outsideCap d i : ℕ) : ℚ) = (d : ℚ) - aDelta d + i + 1 ∧
    0 < outsideCap d i ∧ outsideCap d i < d := by
  have hp : 0 < outsideCap d i := by unfold outsideCap aDelta lastStage at *; omega
  have hlt : outsideCap d i < d := by unfold outsideCap aDelta; omega
  have ha : i + 1 ≤ aDelta d := by unfold aDelta lastStage at *; omega
  have hc : (outsideCap d i : ℚ) = (aDelta d : ℚ) - i - 1 := by
    unfold outsideCap
    push_cast [Nat.cast_sub (by omega : i ≤ aDelta d),
      Nat.cast_sub (by omega : 1 ≤ aDelta d - i)]
    rfl
  refine ⟨hc, ?_, hp, hlt⟩
  rw [Nat.cast_sub hlt.le, hc]
  ring

theorem available_iff_legal {r : V} {s : SearchState V} (hh : History G r s)
    {d i : ℕ} (hi : i ≤ lastStage d) (hd : 3 ≤ d) (m : Move V) :
    Available G (tree G r s) d i m ↔ m.Legal G s.core (outsideCap d i) (beta d i) (i == 0) := by
  have seen := hh.replay_spec.2.1
  let T := tree G r s
  have outside_adj {v w : V} (hv : v ∈ covered G s.core) (hw : w ∉ covered G s.core)
      (hadj : G.Adj v w) : v ∈ T.leafSet :=
    hh.neighbor_outside_is_leaf (seen.symm ▸ hv) (seen.symm ▸ hw) hadj
  have leaf_seen {v : V} (hv : v ∈ T.leafSet) : v ∈ covered G s.core :=
    seen ▸ (mem_filter.mp hv).1
  have cap : outsideCap d i + 1 = aDelta d - i := by unfold outsideCap aDelta lastStage at *; omega
  cases m with
  | e1 l w =>
    simp only [Available, Move.Legal, nz, tree, seen, freshNeighbors, mem_sdiff, G.mem_neighborFinset]
    constructor
    · rintro ⟨hl, ⟨adj, hw⟩, hc⟩
      exact ⟨leaf_seen hl, hw, adj, by omega⟩
    · rintro ⟨hl, hw, adj, hc⟩
      exact ⟨outside_adj hl hw adj, ⟨adj, hw⟩, by omega⟩
  | e2 l =>
    simp only [Available, Move.Legal, nz, tree, seen, freshNeighbors]
    constructor
    · rintro ⟨hl, hc⟩
      exact ⟨leaf_seen hl, hc⟩
    · rintro ⟨hl, hc⟩
      obtain ⟨w, hw⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
      exact ⟨outside_adj hl (mem_sdiff.mp hw).2 ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1), hc⟩
  | e3 l u w =>
    simp only [Available, Move.Legal, outside, tree, seen, mem_sdiff, mem_univ, true_and, beq_iff_eq,
      mem_covered (C := covered G s.core), not_or, not_exists, not_and]
    constructor
    · rintro ⟨hz, hl, hlu, huw, hw, hn⟩
      exact ⟨hz, leaf_seen hl, hlu, huw, hw, hn⟩
    · rintro ⟨hz, hl, hlu, huw, hw, hn⟩
      exact ⟨hz, outside_adj hl (fun hu => hn u hu huw) hlu, hlu, huw, hw, hn⟩

/-- A successful search iteration contributes exactly one move to the replayed sequence. -/
theorem runStage_extensions {vs : List V} (hv : ∀ v, v ∈ vs) (d i fuel : ℕ) (s : SearchState V) :
    ∃ k, Extensions G d i s (runStage G vs d i fuel s).state k := by
  induction fuel generalizing s with
  | zero => exact ⟨0, .nil s⟩
  | succ fuel ih =>
    simp only [runStage, findMoveWithParents_fst hv]
    cases hs : (findMoveCosted G vs d i s.core).1 with
    | none => exact ⟨0, .nil s⟩
    | some m =>
      obtain ⟨k, hk⟩ := ih (m.apply s)
      exact ⟨k+1, .cons (findMoveCosted_legal hs) hk⟩

/-- The deterministic executable chooses one of the traces quantified over in the stage lemmas. -/
theorem executable_trace {vs : List V} (hv : ∀ v, v ∈ vs) (hlen : vs.length = Fintype.card V)
    (default : V) {d : ℕ} (hd : 7 ≤ d) (hmin : ∀ v, d ≤ G.degree v) :
    let r := (maxDegreeRoot G vs default).1
    Trace G r d (fun i => (runStages G vs d r i).state) := by
  let r := (maxDegreeRoot G vs default).1
  have hn : vs ≠ [] := fun he => List.not_mem_nil (he ▸ hv default)
  refine ⟨fun v => (maxDegreeRoot_spec (G := G) hn default).1 v (hv v),
    runStage_extensions hv d 0 _ _, fun i _ => runStage_extensions hv d (i+1) _ _, ?_⟩
  intro i _ m
  have hs : Exhausted G (runStages G vs d r i).state.core (outsideCap d i) (beta d i) (i == 0) := by
    cases i with
    | zero => exact (runStages_spec hv hlen hd hmin r 0).2.1.exhausted
    | succ i => exact ((runStages_spec hv hlen hd hmin r (i+1)).2.2.1 i le_rfl).exhausted
  cases m with
  | e1 l w => exact fun h => (Nat.not_lt_of_ge (hs.e1 l h.1 w h.2.1 h.2.2.1)) h.2.2.2
  | e2 l => exact fun h => (Nat.not_lt_of_ge (hs.e2 l h.1)) h.2
  | e3 l u w => exact fun h => h.2.2.2.2 (hs.e3 h.1 l h.2.1 u h.2.2.1 w h.2.2.2.1)

/-- A sequence of legal moves preserves the invariant relating a core and its replayed tree. -/
theorem Extensions.history {d i k : ℕ} {r : V} {s t : SearchState V}
    (steps : Extensions G d i s t k) (hs : History G r s) : History G r t := by
  induction steps with
  | nil => exact hs
  | cons hm _ ih => exact ih (Move.history hs hm)

/-- Every stage endpoint in a complete trace replays to the current tree. -/
theorem Trace.history {d : ℕ} {r : V} {s : ℕ → SearchState V}
    (run : Trace G r d s) (i : ℕ) (hi : i ≤ lastStage d) : History G r (s i) := by
  induction i with
  | zero =>
    obtain ⟨_, steps⟩ := run.initial
    exact steps.history History.start
  | succ i ih =>
    obtain ⟨_, steps⟩ := run.next i hi
    exact steps.history (ih (by omega))

/-- Stage exhaustion in the search state is exhaustion of the paper's rules
on the actual tree's leaves and outside neighbors. -/
theorem Trace.exhausted_available {d i : ℕ} {r : V} {s : ℕ → SearchState V}
    (run : Trace G r d s) (hd : 3 ≤ d) (hi : i ≤ lastStage d) (m : Move V) :
    ¬ Available G (tree G r (s i)) d i m :=
  fun hm => run.exhausted i hi m ((available_iff_legal (run.history i hi) hi hd m).mp hm)

/-- Unique parent and children (`alg:parent`). Every nonroot tree vertex has one incoming edge.
Its undirected tree degree counts its children plus that parent. -/
theorem parent_and_children {r v : V} {s : SearchState V} (hh : History G r s)
    (hv : v ∈ (tree G r s).seen) (hne : v ≠ r) :
    let T := tree G r s
    (∃! p, (p,v) ∈ T.edges) ∧
    (outputGraph T.edges).degree v = (univ.filter fun w => (v,w) ∈ T.edges).card + 1 ∧
    (v ∈ T.leafSet ↔ ∀ w, (v,w) ∉ T.edges) := by sorry

/-- Initial star (`alg:star`). The maximum-degree root is expanded before stage zero. -/
theorem initial_star {r : V} {d : ℕ} (hd : 7 ≤ d) (hmin : ∀ v, d ≤ G.degree v)
    (hmax : ∀ v, G.degree v ≤ G.degree r) :
    let T := replay G r [r]
    T.edges = (G.neighborFinset r).image (fun w => (r,w)) ∧
    T.nonleaves = {r} ∧ T.leafSet = G.neighborFinset r ∧ d ≤ T.leafSet.card := by sorry

/-- Effect of one expansion (`alg:expand`). Fresh children are leaves. An old leaf
loses leaf status exactly when it acquires a child, including the empty-neighborhood case. -/
theorem expand_status {r v : V} {s : SearchState V} (hh : History G r s)
    (hv : v ∈ (tree G r s).seen) :
    let T := tree G r s
    let U := T.expand G v
    U.seen = T.seen ∪ nz G T v ∧
    U.edges = T.edges ∪ (nz G T v).image (fun w => (v,w)) ∧
    nz G T v ⊆ U.leafSet ∧
    (∀ w ∈ T.seen, w ≠ v → (w ∈ U.leafSet ↔ w ∈ T.leafSet)) ∧
    (v ∈ T.leafSet → (v ∈ U.leafSet ↔ nz G T v = ∅)) := by sorry

/-- **Observation 2** (`obs:inv`). At each intermediate expansion every tree neighbor
of an outside vertex is a leaf. -/
theorem observation2 {r : V} {s : SearchState V} (hh : History G r s) :
    ∀ v ∈ (tree G r s).seen, ∀ w ∈ outside (tree G r s), G.Adj v w →
      v ∈ (tree G r s).leafSet :=
  fun _ hv _ hw hadj => hh.neighbor_outside_is_leaf hv (mem_sdiff.mp hw).2 hadj

/-- An expanded vertex has exhausted its outside neighborhood for the rest
of the history, including when its expansion added no children. -/
theorem expanded_no_outside {r v : V} {s : SearchState V} (hh : History G r s)
    (hv : v ∈ s.core) : nz G (tree G r s) v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨adj, hout⟩ := mem_sdiff.mp hw
  exact hout (hh.replay_spec.2.1.symm ▸
    mem_covered.mpr (.inr ⟨v, hv, (G.mem_neighborFinset _ _).mp adj⟩))

/-- E3 path (`alg:e3-leaf`). The intermediate and end vertices lie outside the tree. -/
theorem e3_leaf {r l u w : V} {s : SearchState V} (hh : History G r s) {d : ℕ}
    (hm : (Move.e3 l u w).Legal G s.core (outsideCap d 0) (beta d 0) true) :
    let T := tree G r s
    l ∈ T.leafSet ∧ u ∈ outside T ∧ w ∈ outside T := by sorry

/-- Vertex partition (`alg:partition`). -/
theorem partition (T : PartialTree V) :
    T.nonleaves.card + T.leafSet.card + (outside T).card = Fintype.card V := by
  have sub : T.leafSet ⊆ T.seen := filter_subset _ _
  rw [PartialTree.nonleaves, card_sdiff_add_card_eq_card sub, outside,
    card_sdiff_of_subset (subset_univ _), card_univ]
  have := card_le_univ T.seen
  omega

/-- Extension growth (`alg:growth`). -/
theorem extension_grows {r : V} {s : SearchState V} (hh : History G r s) {d i : ℕ}
    (hd : 7 ≤ d) (hmin : ∀ v, d ≤ G.degree v) {m : Move V}
    (hm : m.Legal G s.core (outsideCap d i) (beta d i) (i == 0)) :
    (tree G r s).seen.card < (tree G r (m.apply s)).seen.card := by
  simpa only [tree, hh.replay_spec.2.1, (m.history hh hm).replay_spec.2.1] using (m.gain hd hmin hm).2

/-- Stage length and search cost (`alg:stage-cost`). The search bound counts the charged
queries of the deterministic implementation, including an unsuccessful scan. -/
theorem stage_cost {d i k : ℕ} {s t : SearchState V} (hd : 7 ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) {r : V} (_history : History G r s)
    (moves : Extensions G d i s t k)
    (vs : List V) :
    k ≤ Fintype.card V ∧ (findMoveCosted G vs d i s.core).2 ≤ scanCostBound vs.length := by sorry

/-- Final attachment (`alg:attach`). One edge from each outside vertex to its chosen leaf
completes the partial tree to a spanning tree. -/
theorem attach {r : V} {T : PartialTree V} (hv : T.Valid G r) {p : V → V}
    (hp : Parents G T p) :
    let U := T.add (outside T) p
    U.seen = univ ∧ outputGraph U.edges ≤ G ∧ (outputGraph U.edges).IsTree := by sorry

/-- Output leaf census (`alg:leaf-census`). The image counts distinct attachment parents. -/
theorem attachment_census {r : V} {T : PartialTree V} (hv : T.Valid G r) {p : V → V}
    (hp : Parents G T p) :
    let Z := outside T
    let U := T.add Z p
    U.leafSet = (T.leafSet \ Z.image p) ∪ Z ∧
    U.leafSet.card = T.leafSet.card - (Z.image p).card + Z.card := by sorry

/-- **Lemma 3** (`lem:final`). Every admissible attachment preserves at least the final
stage's leaf count and produces a spanning tree. -/
theorem lemma3 {r : V} {T : PartialTree V} (hv : T.Valid G r) {p : V → V}
    (hp : Parents G T p) :
    SpanningTreeWithLeaves G (T.add (outside T) p).edges (T.leafSet.card ≤ ·) := by sorry

/-- E1 gains (`gain:e1`). Both outside neighborhoods in the union are evaluated before
either expansion. -/
theorem gain_e1 {r l w : V} {s : SearchState V} {d i : ℕ} (hh : History G r s)
    (hd : 7 ≤ d) (hi : i ≤ lastStage d)
    (hm : (Move.e1 l w).Legal G s.core (outsideCap d i) (beta d i) (i == 0)) :
    let T := tree G r s
    let U := tree G r ((Move.e1 l w).apply s)
    U.seen \ T.seen = nz G T l ∪ nz G T w ∧
    (U.seen \ T.seen).erase w ⊆ U.leafSet ∧
    U.nonleaves.card ≤ T.nonleaves.card + 2 ∧
    T.leafSet.card + outsideCap d i ≤ U.leafSet.card := by sorry

/-- E2 gains (`gain:e2`). -/
theorem gain_e2 {r l : V} {s : SearchState V} {d i : ℕ} (hh : History G r s)
    (hm : (Move.e2 l).Legal G s.core (outsideCap d i) (beta d i) (i == 0)) :
    let T := tree G r s
    let U := tree G r ((Move.e2 l).apply s)
    U.nonleaves.card = T.nonleaves.card + 1 ∧
    T.leafSet.card + beta d i ≤ U.leafSet.card := by sorry

/-- E3 gains (`gain:e3`). Only the intermediate vertex can fail to remain a leaf
among the end vertex's original neighbors. -/
theorem gain_e3 {r l u w : V} {s : SearchState V} {d : ℕ} (hh : History G r s)
    (hd : 7 ≤ d) (hmin : ∀ v, d ≤ G.degree v)
    (hm : (Move.e3 l u w).Legal G s.core (outsideCap d 0) (beta d 0) true) :
    let T := tree G r s
    let U := tree G r ((Move.e3 l u w).apply s)
    G.neighborFinset w ⊆ outside T ∧ (G.neighborFinset w).erase u ⊆ U.leafSet ∧
    U.nonleaves.card ≤ T.nonleaves.card + 3 ∧
    T.leafSet.card + (d - 2) ≤ U.leafSet.card := by sorry

/-- The two ceiling estimates in Lemma 5 (`gain:ceilings`), with denominators cleared. -/
theorem gain_ceilings {d i : ℕ} (hd : 7 ≤ d) (_hi : i ≤ lastStage d) :
    outsideCap d i ≤ 2 * beta d i ∧ 2 * (d - 2) ≤ 3 * (aDelta d - 1) := by
  unfold outsideCap lastStage beta aDelta at *
  omega

/-- Per-extension ratio estimates before summing over the stage (`lem:ratio`).
The cast precedes subtraction so the deltas are signed. -/
theorem extension_ratio {r : V} {s : SearchState V} {d i : ℕ}
    (hh : History G r s) (hd : 7 ≤ d) (hi : i ≤ lastStage d)
    (hmin : ∀ v, d ≤ G.degree v) {m : Move V}
    (hm : m.Legal G s.core (outsideCap d i) (beta d i) (i == 0)) :
    let T := tree G r s
    let U := tree G r (m.apply s)
    (U.nonleaves.card : ℚ) - T.nonleaves.card ≤
      kappa d i * ((U.leafSet.card : ℚ) - T.leafSet.card) := by sorry

abbrev X (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (s : ℕ → SearchState V) (i : ℕ) : ℚ :=
  (tree G r (s i)).nonleaves.card
abbrev Y (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (s : ℕ → SearchState V) (i : ℕ) : ℚ :=
  (tree G r (s i)).leafSet.card
abbrev Z (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (s : ℕ → SearchState V) (i : ℕ) : ℚ :=
  (outside (tree G r (s i))).card

section
variable {r : V} {d : ℕ} {s : ℕ → SearchState V}
    (hd : 7 ≤ d) (hG : G.Connected) (hmin : ∀ v, d ≤ G.degree v) (run : Trace G r d s)

include run hG in
/-- Stage domination (`alg:stage-dom`). Every outside vertex has a neighbor in the stage tree. -/
theorem stage_dom {i : ℕ} (hi : i ≤ lastStage d) :
    let T := tree G r (s i)
    ∀ w ∈ outside T, ∃ v ∈ T.seen, G.Adj v w := by sorry

include run hG hd hmin in
/-- **Lemma 4** (`lem:struct`). Outside vertices see the tree only through its leaves.
The bounds are the E2 and E1 thresholds at saturation. -/
theorem lemma4 {i : ℕ} (hi : i ≤ lastStage d) :
    let T := tree G r (s i)
    (∀ w ∈ outside T, (∃ v ∈ T.seen, G.Adj v w) ∧
      ∀ v ∈ T.seen, G.Adj v w → v ∈ T.leafSet) ∧
    (∀ v ∈ T.leafSet, (nz G T v).card ≤ beta d i) ∧
    ∀ w ∈ outside T, (nz G T w).card ≤ outsideCap d i ∧
      d - outsideCap d i ≤ (T.leafSet.filter (G.Adj w)).card := by sorry

include run hd hmin in
/-- **Lemma 5** (`lem:ratio`). The differences are rational differences of actual
degree-based counts on consecutive stage trees. -/
theorem lemma5 :
    X G r s 0 ≤ kappa d 0 * Y G r s 0 ∧
    ∀ i, i + 1 ≤ lastStage d →
      X G r s (i+1) - X G r s i ≤ kappa d (i+1) * (Y G r s (i+1) - Y G r s i) := by sorry

include run hG hd hmin in
/-- The cut in Lemma 6 (`eq:cut`). Both endpoint sums count the same cut edges. -/
theorem cut_count {i : ℕ} (hi : i ≤ lastStage d) :
    let T := tree G r (s i)
    let e := ∑ w ∈ outside T, (T.leafSet.filter (G.Adj w)).card
    e = ∑ v ∈ T.leafSet, (nz G T v).card ∧
    (d - outsideCap d i) * (outside T).card ≤ e ∧ e ≤ beta d i * T.leafSet.card := by sorry

include run hG hd hmin in
/-- **Lemma 6** (`lem:z`). -/
theorem lemma6 {i : ℕ} (hi : i ≤ lastStage d) : Z G r s i ≤ c d i * Y G r s i := by sorry

/-- Ordered coefficients (`rec:monotone`). -/
theorem monotone_kappa {i : ℕ} (hd : 7 ≤ d) (hi : i + 1 ≤ lastStage d) :
    kappa d i ≤ kappa d (i+1) := kappa_step (by omega) hi

/-- Strict lower bound for the first positive-stage coefficient (`rec:strict`). -/
theorem strict_kappa (hd : 7 ≤ d) :
    (aDelta d : ℚ) - 2 ≤ (2 * d - 5 : ℚ) / 3 ∧
    6 / (2 * d - 5 : ℚ) ≤ kappa d 1 ∧ kappa d 0 < 6 / (2 * d - 5 : ℚ) := by sorry

include run hG hd hmin in
/-- Base of the leaf induction (`eq:base`). -/
theorem base_count : (Fintype.card V : ℚ) ≤ (kappa d 0 + 1 + c d 0) * Y G r s 0 := by sorry

include run hd hmin in
/-- Summation by parts (`eq:telescope`). The sum over stages strictly between zero
and the current stage is empty at stage one. -/
theorem telescope {i : ℕ} (hi : 1 ≤ i) (hI : i ≤ lastStage d) :
    let y := Y G r s
    let x := X G r s
    let total := x 0 + ∑ j ∈ Icc 1 i, kappa d j * (y j - y (j-1))
    x i ≤ total ∧ total = x 0 - kappa d 1 * y 0 +
      (∑ j ∈ Ico 1 i, (kappa d j - kappa d (j+1)) * y j) + kappa d i * y i := by sorry

include run hG hd hmin in
/-- **Equation (1)** (`eq:rec`). The recurrence inequality is about the observed leaf counts. -/
theorem equation1 {i : ℕ} (hi : 1 ≤ i) (hI : i ≤ lastStage d) :
    let y := Y G r s
    (Fintype.card V : ℚ) + (kappa d 1 - kappa d 0) * y 0 +
      (∑ j ∈ Ico 1 i, (kappa d (j+1) - kappa d j) * y j) ≤
      (1 + c d i + kappa d i) * y i := by sorry

include run hG hd hmin in
/-- Stage induction in Theorem 7 (`rec:stage-leaves`). -/
theorem stage_leaves {i : ℕ} (hi : i ≤ lastStage d) :
    eta d i * Fintype.card V ≤ Y G r s i := by sorry

end

/-- **Remark 11** (`rem:cost`). For the implementation's charged graph queries and tree
updates, the cached-parent attachment uses at most one pass over the vertices. -/
theorem remark11 {vs : List V} (hv : ∀ v, v ∈ vs) (hlen : vs.length = Fintype.card V)
    (default : V) {d : ℕ} (hd : 7 ≤ d) (hG : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    let out := constructManyLeavesTree G vs default d
    out.attachSteps ≤ Fintype.card V ∧ out.totalSteps ≤ 6 * Fintype.card V ^ 4 := by
  have h := constructManyLeavesTree_spec hv hlen default hd hG hmin
  exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

end ManyLeaves.Paper
