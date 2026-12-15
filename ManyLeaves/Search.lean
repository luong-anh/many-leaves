module

public import ManyLeaves.General
public import Mathlib.Data.List.OfFn

@[expose] public section
open SimpleGraph Finset
namespace ManyLeaves

/-- The witnesses for the paper's three extension rules, in expansion order. -/
inductive Move (V : Type*)
  | e1 (leaf next : V)
  | e2 (leaf : V)
  | e3 (leaf next last : V)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Move.Legal (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (a b : ℕ) (zero : Bool) : Move V → Prop
  | .e1 l w => l ∈ covered G C ∧ w ∉ covered G C ∧ G.Adj l w ∧
      a < (freshNeighbors G C w).card
  | .e2 l => l ∈ covered G C ∧ b < (freshNeighbors G C l).card
  | .e3 l u w => zero = true ∧ l ∈ covered G C ∧ G.Adj l u ∧ G.Adj u w ∧
      w ∉ covered G (covered G C)

instance (C : Finset V) (a b : ℕ) (zero : Bool) (m : Move V) :
    Decidable (m.Legal G C a b zero) := by
  cases m <;> unfold Move.Legal <;> infer_instance

/-- Executable legality check using precomputed closed neighborhoods `B = covered G C`
and (for stage zero) `Q = covered G B`. -/
def Move.legalWith (G : SimpleGraph V) [DecidableRel G.Adj] (B Q : Finset V)
    (a b : ℕ) (zero : Bool) : Move V → Bool
  | .e1 l w => decide (l ∈ B) && decide (w ∉ B) && decide (G.Adj l w) &&
      decide (a < (G.neighborFinset w \ B).card)
  | .e2 l => decide (l ∈ B) && decide (b < (G.neighborFinset l \ B).card)
  | .e3 l u w => zero && decide (l ∈ B) && decide (G.Adj l u) && decide (G.Adj u w) &&
      decide (w ∉ Q)

theorem Move.legalWith_eq_true_iff {C : Finset V} {a b : ℕ} {zero : Bool} {m : Move V} :
    m.legalWith G (covered G C) (covered G (covered G C)) a b zero = true ↔
      m.Legal G C a b zero := by
  cases m <;> simp [Move.legalWith, Move.Legal, freshNeighbors, and_assoc]

theorem Move.legalWith_false_eq_true_iff {C Q : Finset V} {a b : ℕ} {m : Move V} :
    m.legalWith G (covered G C) Q a b false = true ↔ m.Legal G C a b false := by
  cases m <;> simp [Move.legalWith, Move.Legal, freshNeighbors, and_assoc]

/-- Deterministic candidate list for a stage. E3 triples are generated only at stage zero. -/
def stageCandidates (vs : List V) (zero : Bool) : List (Move V) :=
  (vs.flatMap fun l => vs.map (Move.e1 l)) ++ vs.map Move.e2 ++
    if zero then (vs.flatMap fun l => vs.flatMap fun u => vs.map (Move.e3 l u)) else []

theorem mem_stageCandidates_of_legal {vs : List V} (hv : ∀ v, v ∈ vs)
    {C : Finset V} {a b : ℕ} {zero : Bool} {m : Move V}
    (hm : m.Legal G C a b zero) : m ∈ stageCandidates vs zero := by
  cases m with
  | e1 l w => simp [stageCandidates, hv]
  | e2 l => simp [stageCandidates, hv]
  | e3 l u w =>
    have hz : zero = true := hm.1
    subst hz
    simp [stageCandidates, hv]

/-- Elementary query cost of testing one candidate move on an `n`-vertex graph
with precomputed `B = covered G C` and `Q = covered G B`. -/
def moveCheckCost (n : ℕ) : Move V → ℕ
  | .e1 _ _ => n + 3
  | .e2 _ => n + 1
  | .e3 _ _ _ => 4

/-- Deterministic linear scan over candidates that records the exact query cost spent. -/
def scanCandidates (n : ℕ) (p : Move V → Bool) : List (Move V) → Option (Move V) × ℕ
  | [] => (none, 0)
  | m :: ms =>
    let step := moveCheckCost n m
    if p m then (some m, step)
    else
      let rest := scanCandidates n p ms
      (rest.1, step + rest.2)

omit [Fintype V] [DecidableEq V] in
theorem scanCandidates_fst (n : ℕ) (p : Move V → Bool) (ms : List (Move V)) :
    (scanCandidates n p ms).1 = ms.find? p := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases h : p m <;> simp [scanCandidates, h, ih]

omit [Fintype V] [DecidableEq V] in
theorem scanCandidates_snd_le (n : ℕ) (p : Move V → Bool) (ms : List (Move V)) :
    (scanCandidates n p ms).2 ≤ (ms.map (moveCheckCost n)).sum := by
  induction ms with
  | nil => simp [scanCandidates]
  | cons m ms ih =>
    simp only [scanCandidates, List.map_cons, List.sum_cons]
    split
    · exact Nat.le_add_right _ _
    · exact Nat.add_le_add_left ih _

omit [Fintype V] [DecidableEq V] in
private theorem sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

omit [Fintype V] [DecidableEq V] in
private theorem sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

omit [Fintype V] [DecidableEq V] in
theorem stageCandidates_cost_le (vs : List V) (zero : Bool) :
    ((stageCandidates vs zero).map (moveCheckCost vs.length)).sum ≤
      (if zero then 5 * vs.length ^ 3 else vs.length ^ 3) + 4 * vs.length ^ 2 + vs.length := by
  set n := vs.length
  have he1 : ((vs.flatMap fun l => vs.map (Move.e1 l)).map (moveCheckCost n)).sum =
      n * (n * (n + 3)) := by
    rw [List.map_flatMap, sum_flatMap]
    have hinner : ∀ l, ((vs.map (Move.e1 l)).map (moveCheckCost n)).sum = n * (n + 3) := by
      intro l
      rw [List.map_map]
      exact sum_map_const vs (n + 3)
    simp only [hinner]
    exact sum_map_const vs (n * (n + 3))
  have he2 : ((vs.map Move.e2).map (moveCheckCost n)).sum = n * (n + 1) := by
    rw [List.map_map]
    exact sum_map_const vs (n + 1)
  have he3 : ((vs.flatMap fun l => vs.flatMap fun u => vs.map (Move.e3 l u)).map
      (moveCheckCost n)).sum = n * (n * (n * 4)) := by
    rw [List.map_flatMap, sum_flatMap]
    have h1 : ∀ l, ((vs.flatMap fun u => vs.map (Move.e3 l u)).map (moveCheckCost n)).sum =
        n * (n * 4) := by
      intro l
      rw [List.map_flatMap, sum_flatMap]
      have h2 : ∀ u, ((vs.map (Move.e3 l u)).map (moveCheckCost n)).sum = n * 4 := by
        intro u
        rw [List.map_map]
        exact sum_map_const vs 4
      simp only [h2]
      exact sum_map_const vs (n * 4)
    simp only [h1]
    exact sum_map_const vs (n * (n * 4))
  cases zero <;> simp only [stageCandidates, List.map_append, List.sum_append,
    Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, he1, he2, he3] <;>
    ring_nf <;> omega

/-- Upper bound on the cost of one call to `findMoveCosted` on an `n`-vertex graph. -/
def scanCostBound (n : ℕ) : ℕ := 5 * n ^ 3 + 6 * n ^ 2 + n

/-- Find the first legal move for stage `i`, charging `n^2` to build `B = covered G C`,
an additional `n^2` at stage zero to build `Q = covered G B`, and the exact scan cost. -/
def findMoveCosted (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (d i : ℕ)
    (C : Finset V) : Option (Move V) × ℕ :=
  let n := vs.length
  let B := covered G C
  let zero := i == 0
  let Q := if zero then covered G B else ∅
  let setupCost := if zero then 2 * n ^ 2 else n ^ 2
  let scan := scanCandidates n (Move.legalWith G B Q (outsideCap d i) (beta d i) zero)
    (stageCandidates vs zero)
  (scan.1, setupCost + scan.2)

theorem findMoveCosted_legal {vs : List V} {d i : ℕ} {C : Finset V} {m : Move V}
    (h : (findMoveCosted G vs d i C).1 = some m) :
    m.Legal G C (outsideCap d i) (beta d i) (i == 0) := by
  unfold findMoveCosted at h
  dsimp only at h
  rw [scanCandidates_fst] at h
  have hp := List.find?_some h
  cases hz : (i == 0) <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  · exact (Move.legalWith_false_eq_true_iff (G := G)).mp hp
  · exact (Move.legalWith_eq_true_iff (G := G)).mp hp

theorem findMoveCosted_none_iff {vs : List V} (hv : ∀ v, v ∈ vs) {d i : ℕ} {C : Finset V} :
    (findMoveCosted G vs d i C).1 = none ↔
      ∀ m : Move V, ¬ m.Legal G C (outsideCap d i) (beta d i) (i == 0) := by
  unfold findMoveCosted
  dsimp only
  rw [scanCandidates_fst, List.find?_eq_none]
  constructor
  · intro h m hm
    have hmem := mem_stageCandidates_of_legal hv hm
    have hne := h m hmem
    cases hz : (i == 0) <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at hne hm
    · exact hne ((Move.legalWith_false_eq_true_iff (G := G)).mpr hm)
    · exact hne ((Move.legalWith_eq_true_iff (G := G)).mpr hm)
  · intro h m _ hp
    cases hz : (i == 0) <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at hp h
    · exact h m ((Move.legalWith_false_eq_true_iff (G := G)).mp hp)
    · exact h m ((Move.legalWith_eq_true_iff (G := G)).mp hp)

theorem findMoveCosted_steps_le {vs : List V} {d i : ℕ} {C : Finset V} :
    (findMoveCosted G vs d i C).2 ≤ scanCostBound vs.length := by
  unfold findMoveCosted scanCostBound
  dsimp only
  cases (i == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine (Nat.add_le_add_left ((scanCandidates_snd_le ..).trans (stageCandidates_cost_le vs false)) _).trans ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · refine (Nat.add_le_add_left ((scanCandidates_snd_le ..).trans (stageCandidates_cost_le vs true)) _).trans ?_
    simp only [↓reduceIte]
    omega

/-- Stage zero already computes the closed neighborhood of B for E3. Keep the
first witness for each reached outside vertex so final attachment can reuse it. -/
def witnessEdges (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (B : Finset V) : Finset (V × V) :=
  ((vs.filter (fun v => decide (v ∉ B))).filterMap fun w =>
    (vs.find? fun u => decide (u ∈ B ∧ G.Adj u w)).map (fun u => (u,w))).toFinset

omit [Fintype V] in
theorem mem_witnessEdges {vs : List V} (hv : ∀ v, v ∈ vs) {B : Finset V} {u w : V} :
    (u,w) ∈ witnessEdges G vs B ↔ w ∉ B ∧
      (vs.find? fun v => decide (v ∈ B ∧ G.Adj v w)) = some u := by
  simp [witnessEdges, List.mem_filterMap, hv, Option.map_eq_some_iff]

theorem witnessEdges_cover {vs : List V} (hv : ∀ v, v ∈ vs) (B : Finset V) :
    B ∪ (witnessEdges G vs B).image Prod.snd = covered G B := by
  ext w
  simp only [mem_union, mem_image, mem_covered]
  constructor
  · rintro (hw | ⟨⟨u,v⟩,he,rfl⟩)
    · exact .inl hw
    · have hu := ((mem_witnessEdges hv).mp he).2
      exact .inr ⟨u, of_decide_eq_true (List.find?_some (p := fun t => decide (t ∈ B ∧ G.Adj t v)) hu)⟩
  · rintro (hw | ⟨u,hu,ha⟩)
    · exact .inl hw
    · by_cases hw : w ∈ B
      · exact .inl hw
      · cases hf : vs.find? (fun v => decide (v ∈ B ∧ G.Adj v w)) with
        | some v => exact .inr ⟨(v,w),(mem_witnessEdges hv).mpr ⟨hw,hf⟩, rfl⟩
        | none => exact ((List.find?_eq_none.mp hf) u (hv u) (decide_eq_true ⟨hu,ha⟩)).elim

def findMoveWithParents (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)
    (d i : ℕ) (C : Finset V) : (Option (Move V) × ℕ) × Finset (V × V) :=
  if i = 0 then
    let B := covered G C
    let parents := witnessEdges G vs B
    let Q := B ∪ parents.image Prod.snd
    let scan := scanCandidates vs.length (Move.legalWith G B Q (outsideCap d 0) (beta d 0) true)
      (stageCandidates vs true)
    ((scan.1, 2 * vs.length ^ 2 + scan.2), parents)
  else (findMoveCosted G vs d i C, ∅)

@[simp] theorem findMoveWithParents_fst {vs : List V} (hv : ∀ v, v ∈ vs) (d i : ℕ) (C : Finset V) :
    (findMoveWithParents G vs d i C).1 = findMoveCosted G vs d i C := by
  by_cases hi : i = 0
  · subst i
    simp [findMoveWithParents, findMoveCosted, witnessEdges_cover hv]
  · simp [findMoveWithParents, hi]

/-- Expansion order is stored in reverse for constant-time insertion. -/
structure SearchState (V : Type*) where
  core : Finset V
  order : List V

def SearchState.expand (S : SearchState V) (v : V) : SearchState V :=
  ⟨insert v S.core, v :: S.order⟩

def Move.apply (S : SearchState V) : Move V → SearchState V
  | .e1 l w => (S.expand l).expand w
  | .e2 l => S.expand l
  | .e3 l u w => ((S.expand l).expand u).expand w

/-- State-update cost of applying a move: one unit per core/order insertion. -/
def Move.applyCost : Move V → ℕ
  | .e1 _ _ => 2
  | .e2 _ => 1
  | .e3 _ _ _ => 3

omit [Fintype V] [DecidableEq V] in
theorem Move.applyCost_le (m : Move V) : m.applyCost ≤ 3 := by
  cases m <;> simp [Move.applyCost]

omit [Fintype V] in
theorem Move.order_length (S : SearchState V) (m : Move V) :
    (m.apply S).order.length = S.order.length + m.applyCost := by
  cases m <;> simp [Move.apply, SearchState.expand, Move.applyCost]

inductive History (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : SearchState V → Prop
  | start : History G r ⟨{r}, [r]⟩
  | expand {S v} : History G r S → v ∈ covered G S.core → History G r (S.expand v)

theorem History.core {r : V} {S : SearchState V} (h : History G r S) : Core G r S.core := by
  induction h with
  | start => exact Core.singleton r
  | expand _ hv ih => exact ih.insert hv

theorem Move.history {r : V} {S : SearchState V} {d i : ℕ} {m : Move V}
    (hh : History G r S) (hm : m.Legal G S.core (outsideCap d i) (beta d i) (i == 0)) :
    History G r (m.apply S) := by
  cases m with
  | e1 l w =>
    exact (hh.expand hm.1).expand (mem_covered.mpr (.inr ⟨l, mem_insert_self .., hm.2.2.1⟩))
  | e2 l => exact hh.expand hm.1
  | e3 l u w =>
    exact ((hh.expand hm.2.1).expand
      (mem_covered.mpr (.inr ⟨l, mem_insert_self .., hm.2.2.1⟩))).expand
      (mem_covered.mpr (.inr ⟨u, mem_insert_self .., hm.2.2.2.1⟩))

omit [Fintype V] in
theorem Move.grows (S : SearchState V) (m : Move V) : S.core ⊆ (m.apply S).core := by
  cases m with
  | e1 => exact (subset_insert _ _).trans (subset_insert _ _)
  | e2 => exact subset_insert _ _
  | e3 => exact ((subset_insert _ _).trans (subset_insert _ _)).trans (subset_insert _ _)

theorem Move.gain {S : SearchState V} {d i : ℕ} {m : Move V} (hd : 7 ≤ d)
    (hmin : ∀ v, d ≤ G.degree v)
    (hm : m.Legal G S.core (outsideCap d i) (beta d i) (i == 0)) :
    Efficient G (stageP d i) (stageQ i) S.core (m.apply S).core ∧
      (covered G S.core).card < (covered G (m.apply S).core).card := by
  obtain ⟨ha, hb⟩ := stage_budget (i := i) (by omega : 3 ≤ d)
  cases m with
  | e1 l w =>
    have hg := e1_gain (l := l) hm.2.1
    have h1 := card_insert_le l S.core
    have h2 := card_insert_le w (insert l S.core)
    have hn := hm.2.2.2
    change Efficient G _ _ _ (insert w (insert l S.core)) ∧ _ < (covered G (insert w (insert l S.core))).card
    exact ⟨efficient_of_gain (k := 2) (m := outsideCap d i+2) (by omega) (by omega) ha, by omega⟩
  | e2 l =>
    have hg := e2_gain (G := G) (C := S.core) (l := l)
    have hn := hm.2
    change Efficient G _ _ _ (insert l S.core) ∧ _ < (covered G (insert l S.core)).card
    exact ⟨efficient_of_gain (k := 1) (m := beta d i+1) (card_insert_le ..)
      (by omega) (by simpa using hb), by omega⟩
  | e3 l u w =>
    have hi : i = 0 := beq_iff_eq.mp hm.1
    subst i
    have hg := e3_gain (l := l) (u := u) hm.2.2.2.2
    have h1 := card_insert_le l S.core
    have h2 := card_insert_le u (insert l S.core)
    have h3 := card_insert_le w (insert u (insert l S.core))
    have := hmin w
    change Efficient G _ _ _ (insert w (insert u (insert l S.core))) ∧ _ < (covered G (insert w (insert u (insert l S.core)))).card
    exact ⟨efficient_of_gain (k := 3) (m := d+1) (by omega) (by omega)
        (by simp [stageP, stageQ, Nat.mul_comm]), by omega⟩

/-- Result of running one or more stages: the search state, total scans (moves plus exits),
and exact step count in the query cost model. -/
structure StageRun (V : Type*) where
  state : SearchState V
  scans : ℕ
  steps : ℕ
  parents : Finset (V × V) := ∅

def runStage (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (d i : ℕ) :
    ℕ → SearchState V → StageRun V
  | 0, S => ⟨S, 0, 0, ∅⟩
  | fuel + 1, S =>
    let data := findMoveWithParents G vs d i S.core
    let scan := data.1
    match scan.1 with
    | none => ⟨S, 1, scan.2, data.2⟩
    | some move =>
      let result := runStage G vs d i fuel (move.apply S)
      ⟨result.state, result.scans + 1, scan.2 + move.applyCost + result.steps, result.parents⟩

theorem runStage_spec {vs : List V} (hv : ∀ v, v ∈ vs) {d i fuel : ℕ} {r : V}
    (hd : 7 ≤ d) (hmin : ∀ v, d ≤ G.degree v) {S : SearchState V} (hh : History G r S)
    (hf : Fintype.card V - (covered G S.core).card < fuel) :
    let out := runStage G vs d i fuel S
    History G r out.state ∧
      StageResult G r d i S.core out.state.core ∧
      out.scans + (covered G S.core).card ≤ (covered G out.state.core).card + 1 ∧
      out.state.order.length + 3 * (covered G S.core).card ≤
        S.order.length + 3 * (covered G out.state.core).card ∧
      out.steps ≤ out.scans * (scanCostBound vs.length + 3) := by
  induction fuel generalizing S with
  | zero => omega
  | succ fuel ih =>
    simp only [runStage, findMoveWithParents_fst hv]
    have hscan_le : (findMoveCosted G vs d i S.core).2 ≤ scanCostBound vs.length :=
      findMoveCosted_steps_le
    cases hres : (findMoveCosted G vs d i S.core).1 with
    | none =>
      dsimp only
      have no := (findMoveCosted_none_iff hv).mp hres
      refine ⟨hh, ⟨hh.core, Subset.rfl, le_rfl, ?_⟩, by omega, by omega, by omega⟩
      exact ⟨fun l hl => Nat.le_of_not_gt (fun h => no (.e2 l) ⟨hl, h⟩),
        fun l hl w hw hlw => Nat.le_of_not_gt (fun h => no (.e1 l w) ⟨hl, hw, hlw, h⟩),
        fun hz l hl u hlu w huw => by
          by_contra h
          exact no (.e3 l u w) ⟨hz, hl, hlu, huw, h⟩⟩
    | some m =>
      dsimp only
      have hm := findMoveCosted_legal hres
      have ⟨cost, gain⟩ := m.gain hd hmin hm
      have hle := card_le_card (subset_univ (covered G (m.apply S).core))
      rw [card_univ] at hle
      obtain ⟨hh', ⟨hc, hg, he', hs⟩, hscans, hlen, hsteps⟩ := ih (m.history hh hm) (by omega)
      have hord := m.order_length S
      have hcost := m.applyCost_le
      refine ⟨hh', ⟨hc, (m.grows S).trans hg, ?_, hs⟩, ?_, ?_, ?_⟩
      · unfold Efficient at *
        omega
      · omega
      · omega
      · rw [Nat.add_mul, Nat.one_mul]
        omega

theorem runStage_zero_parents {vs : List V} (hv : ∀ v, v ∈ vs) {d : ℕ} (hd : 7 ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) (fuel : ℕ) (S : SearchState V)
    (hf : Fintype.card V - (covered G S.core).card < fuel) :
    let out := runStage G vs d 0 fuel S
    out.parents = witnessEdges G vs (covered G out.state.core) := by
  induction fuel generalizing S with
  | zero => omega
  | succ fuel ih =>
    simp only [runStage, findMoveWithParents_fst hv]
    split
    · simp [findMoveWithParents]
    · rename_i m hm
      have hg := (m.gain hd hmin (findMoveCosted_legal hm)).2
      have hle := card_le_card (subset_univ (covered G (m.apply S).core))
      rw [card_univ] at hle
      exact ih _ (by omega)

end ManyLeaves
