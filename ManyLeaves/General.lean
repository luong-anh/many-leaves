module
public import ManyLeaves.Recurrence
public import ManyLeaves.Stages
public import ManyLeaves.Attachment
import Mathlib.Tactic.Linarith

public section
open SimpleGraph Finset
namespace ManyLeaves
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
private abbrev x (C : Finset V) : ℚ := C.card
private abbrev y (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : ℚ :=
  ((covered G C).card : ℚ) - x C

private theorem cost {C D : Finset V} {s t : ℕ} (hs : 0 < s)
    (h : Efficient G (s + t) t C D) :
    x D - x C ≤ ((t : ℚ) / s) * (y G D - y G C) := by
  unfold Efficient at h
  have h' : ((s:ℚ) + t) * D.card + t * (covered G C).card ≤ ((s:ℚ) + t) * C.card + t * (covered G D).card := by
    exact_mod_cast h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hs : (0:ℚ)<s)]
  unfold y x
  linarith only [h']

private theorem cut {d i : ℕ} {C : Finset V} {zero : Bool} (hd : 3 ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) (hs : Exhausted G C (outsideCap d i) (beta d i) zero)
    (dom : ∀ v, v ∈ covered G (covered G C)) :
    (Fintype.card V : ℚ) ≤ x C + (1 + c d i) * y G C := by
  have h := boundary_count hmin dom hs
  have hB := card_le_card (subset_univ (covered G C))
  rw [card_univ] at hB
  have hC := card_le_card (subset_covered (G := G) C)
  have h' := (Nat.cast_le (α := ℚ)).mpr h
  push_cast [Nat.cast_sub hB, Nat.cast_sub hC] at h'
  have hpos : 0 < d - outsideCap d i := by unfold outsideCap aDelta; omega
  have hp : (0:ℚ) < (d - outsideCap d i : ℕ) := by exact_mod_cast hpos
  unfold c y x
  rw [add_mul, div_mul_eq_mul_div]
  have hz : (Fintype.card V : ℚ) - (covered G C).card ≤
      (beta d i : ℚ) * ((covered G C).card - C.card) / (d - outsideCap d i : ℕ) := by
    apply (le_div_iff₀ hp).mpr
    linarith only [h']
  linarith only [hz]

@[expose] def stageP (d i : ℕ) := if i = 0 then d + 1 else outsideCap d i + 2
@[expose] def stageQ (i : ℕ) := if i = 0 then 3 else 2

theorem stage_budget {d i : ℕ} (hd : 3 ≤ d) :
    stageP d i * 2 ≤ stageQ i * (outsideCap d i + 2) ∧
    stageP d i ≤ stageQ i * (beta d i + 1) := by
  by_cases h : i = 0 <;> simp only [stageP, stageQ, h, ite_true, ite_false] <;>
    unfold outsideCap aDelta beta <;> omega

structure StageResult (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (d i : ℕ)
    (C D : Finset V) : Prop where
  core : Core G r D
  grows : C ⊆ D
  efficient : Efficient G (stageP d i) (stageQ i) C D
  exhausted : Exhausted G D (outsideCap d i) (beta d i) (i == 0)

@[expose] def boundarySize (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : ℚ := ((covered G C).card : ℚ) - (C.card : ℚ)

theorem certified_stages {d : ℕ} (hd : 3 ≤ d) (hG : G.Connected)
    (hmin : ∀ v, d ≤ G.degree v) (r : V) (C : ℕ → Finset V)
    (hzero : StageResult G r d 0 {r} (C 0))
    (hstage : ∀ i, i + 1 ≤ lastStage d → StageResult G r d (i + 1) (C i) (C (i + 1))) :
    (∀ v, v ∈ covered G (covered G (C (lastStage d)))) ∧
      eta d (lastStage d) * Fintype.card V ≤ boundarySize G (C (lastStage d)) := by
  let n : ℚ := Fintype.card V
  let target (i : ℕ) := eta d i * n
  -- The second inequality retains the counting information needed at the next stage.
  have stages (i : ℕ) (hi : i ≤ lastStage d) : (∀ v, v ∈ covered G (covered G (C i))) ∧ target i ≤ y G (C i) ∧
      x (C i) + (1 + c d i + kappa d i) * target i ≤ n + kappa d i * y G (C i) := by
    induction i with
    | zero =>
      obtain ⟨hc, _, he, hs⟩ := hzero
      have dom := stage_zero_covers_twice hc hs hG
      have hcensus := cut hd hmin hs dom
      have he' : Efficient G ((d - 2) + 3) 3 {r} (C 0) := by
        change Efficient G (d+1) 3 _ _ at he
        rwa [show d - 2 + 3 = d + 1 by omega]
      have growth := cost (by omega : 0 < d - 2) he'
      have hn : G.neighborFinset r ⊆ covered G {r} := fun v hv =>
        mem_covered.mpr (.inr ⟨r, mem_singleton_self _, (G.mem_neighborFinset _ _).mp hv⟩)
      have initial := card_le_card hn
      rw [G.card_neighborFinset_eq_degree] at initial
      have hsize : (d:ℚ) ≤ (covered G {r}).card := by exact_mod_cast (hmin r).trans initial
      have hstart : x ({r} : Finset V) ≤ kappa d 0 * y G {r} := by
        unfold x y kappa
        simp only [x, card_singleton, Nat.cast_one]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast (by omega : 0 < d - 2) : (0:ℚ)<(d - 2 : ℕ))]
        rw [Nat.cast_sub (by omega : 2 ≤ d)]
        have hdq : (3:ℚ) ≤ d := by exact_mod_cast hd
        linarith only [hdq, hsize]
      change x (C 0) - x {r} ≤ kappa d 0 * (y G (C 0) - y G {r}) at growth
      have hx : x (C 0) ≤ kappa d 0 * y G (C 0) := by linarith only [growth, hstart]
      have bal : (1 + c d 0 + kappa d 0) * target 0 = n := by
        dsimp only [target]; rw [← mul_assoc, eta_zero_balance, one_mul]
      have pos : 0 < 1 + c d 0 + kappa d 0 := by
        have := c_nonneg d 0; have := kappa_nonneg d 0; linarith
      refine ⟨dom, (le_of_mul_le_mul_left ?_ pos), by linarith only [hx, bal]⟩
      change n ≤ _ at hcensus
      linarith only [bal, hcensus, hx]
    | succ i ih =>
      obtain ⟨dom, hy, hcredit⟩ := ih (by omega)
      let s := outsideCap d (i + 1)
      have hpos : 0 < s := by unfold s outsideCap aDelta lastStage at *; omega
      obtain ⟨_, hCD, he, hs⟩ := hstage i hi
      change Efficient G (s + 2) 2 (C i) (C (i + 1)) at he
      have dom' := fun v => covered_mono (covered_mono hCD) (dom v)
      have hcensus := cut hd hmin hs dom'
      change n ≤ _ at hcensus
      have growth := cost hpos he
      change x (C (i+1)) - x (C i) ≤ kappa d (i+1) * (y G (C (i+1)) - y G (C i)) at growth
      have credit := mul_nonneg (sub_nonneg.mpr (kappa_step hd hi)) (sub_nonneg.mpr hy)
      have bal : (1 + c d (i+1) + kappa d (i+1)) * target (i+1) =
          (1 + c d i + kappa d (i+1)) * target i := by
        dsimp only [target]; rw [← mul_assoc, eta_balance, mul_assoc]
      have hx : x (C (i+1)) + (1 + c d (i+1) + kappa d (i+1)) * target (i+1) ≤
          n + kappa d (i+1) * y G (C (i+1)) := by
        linarith only [bal, credit, hcredit, growth]
      have pos : 0 < 1 + c d (i+1) + kappa d (i+1) := by
        have := c_nonneg d (i+1); have := kappa_nonneg d (i+1); linarith
      exact ⟨dom', le_of_mul_le_mul_left (by linarith only [hcensus, hx]) pos, hx⟩
  exact ⟨(stages _ le_rfl).1, (stages _ le_rfl).2.1⟩

omit [DecidableEq V] in
/-- Theorem 7, existence part, for any supplied lower bound on minimum degree. -/
theorem general_many_leaves_of_three_le {d : ℕ} (hd : 3 ≤ d) (hG : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    ∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧
      eta d (lastStage d) * Fintype.card V ≤ ((leaves T).card : ℚ) := by
  classical
  obtain ⟨r⟩ := hG.nonempty
  have oneStage (i) (C : Finset V) (hc : Core G r C) : ∃ D, StageResult G r d i C D := by
    obtain ⟨D, hD, hsub, he, hs⟩ := saturate hc (stageP d i) (stageQ i)
    obtain ⟨ha, hb⟩ := stage_budget (i := i) hd
    refine ⟨D, hD, hsub, he, hs.exhausted hD hmin ha hb ?_⟩
    intro hi
    have : i = 0 := beq_iff_eq.mp hi
    subst i
    simp [stageP, stageQ, Nat.mul_comm]
  let next (i) (S : {C : Finset V // Core G r C}) :=
    Classical.choose (oneStage i S.val S.property)
  have spec (i) (S : {C : Finset V // Core G r C}) := Classical.choose_spec (oneStage i S.val S.property)
  let run : ℕ → {C : Finset V // Core G r C} :=
    Nat.rec ⟨next 0 ⟨{r}, Core.singleton r⟩, (spec 0 ⟨{r}, Core.singleton r⟩).core⟩
      (fun i S => ⟨next (i+1) S, (spec (i+1) S).core⟩)
  obtain ⟨dom, hy⟩ := certified_stages hd hG hmin r (fun i => (run i).val)
    (spec 0 ⟨{r}, Core.singleton r⟩) (fun i _ => spec (i+1) (run i))
  obtain ⟨T, span, tree, hT⟩ := finish (run (lastStage d)).property dom
  refine ⟨T, span, tree, hy.trans ?_⟩
  have h := (Nat.cast_le (α := ℚ)).mpr hT
  rwa [Nat.cast_sub (card_le_card (subset_covered _))] at h

omit [DecidableEq V] in
theorem general_many_leaves {d : ℕ} (hd : 7 ≤ d) (hG : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    ∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧
      eta d (lastStage d) * Fintype.card V ≤ ((leaves T).card : ℚ) :=
  general_many_leaves_of_three_le (by omega) hG hmin

end ManyLeaves
