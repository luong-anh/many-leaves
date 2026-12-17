module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
open Finset SimpleGraph

namespace ManyLeaves.Literature.Alon

/-- Lemma 3.2 of *Spanning trees with few non-leaves*. Multiplying each summand
by `(k + 1) * p` shifts its binomial coefficient to row `k + 1`. The omitted
index zero supplies the final subtraction. -/
theorem binomial_reciprocal (k : ℕ) (p : ℝ) (hp : 0 < p) :
    (∑ i ∈ range (k+1), (k.choose i : ℝ) * p^i * (1-p)^(k-i) / (i+1)) =
      (1-(1-p)^(k+1)) / ((k+1)*p) := by
  have hden : 0 < ((k : ℝ) + 1) * p := mul_pos (by positivity) hp
  apply (eq_div_iff hden.ne').mpr
  rw [sum_mul]
  have hterm (i : ℕ) (_hi : i ∈ range (k+1)) :
      ((k.choose i : ℝ) * p^i * (1-p)^(k-i) / (i+1)) * ((k+1)*p) =
        ((k+1).choose (i+1) : ℝ) * p^(i+1) * (1-p)^(k+1-(i+1)) := by
    rw [Nat.add_sub_add_right, pow_succ]
    have hc : ((k : ℝ)+1) * (k.choose i : ℝ) =
        ((k+1).choose (i+1) : ℝ) * ((i : ℝ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq k i
    calc
      _ = (((k : ℝ)+1) * (k.choose i : ℝ)) * (p^i * p * (1-p)^(k-i)) / (i+1) := by ring
      _ = _ := by
        rw [hc]
        field_simp [show ((i : ℝ)+1) ≠ 0 by positivity]
  rw [sum_congr rfl hterm]
  let term (i : ℕ) := ((k+1).choose i : ℝ) * p^i * (1-p)^(k+1-i)
  change (∑ i ∈ range (k+1), term (i+1)) = _
  have binom : ∑ i ∈ range (k+1+1), term i = 1 := by
    have h := add_pow p (1-p) (k+1)
    simp only [add_sub_cancel, one_pow] at h
    simpa [term, mul_comm, mul_left_comm, mul_assoc] using h.symm
  rw [sum_range_succ'] at binom
  have hzero : term 0 = (1-p)^(k+1) := by simp [term]
  rw [hzero] at binom
  linarith

/-- Lemma 3.3 of *Spanning trees with few non-leaves*. In a component of order
`m`, every vertex contributes at least `1/m`. Sum first over the vertices of
each component, then use Mathlib's partition of vertices into components. -/
theorem components_le_sum_reciprocal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Nat.card G.ConnectedComponent : ℝ) ≤ ∑ v : V, (1 : ℝ) / (G.degree v + 1) := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let (c : G.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
  have one (c : G.ConnectedComponent) :
      (1 : ℝ) ≤ ∑ v : c.supp, (1 : ℝ) / (G.degree v.val + 1) := by
    let : Nonempty c.supp := c.nonempty_supp.to_subtype
    have hm : 0 < Fintype.card c.supp := Fintype.card_pos
    have hdeg (v : c.supp) : G.degree v.val + 1 ≤ Fintype.card c.supp := by
      let S : Finset V := insert v.val (G.neighborFinset v.val)
      have hs : S ⊆ c.supp.toFinset := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact c.supp.mem_toFinset.mpr v.property
        · exact c.supp.mem_toFinset.mpr ((c.mem_supp_congr_adj
            ((G.mem_neighborFinset _ _).mp hw)).mp v.property)
      simpa [S, Set.toFinset_card, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v.val)]
        using card_le_card hs
    calc
      (1 : ℝ) = ∑ _ : c.supp, (1 : ℝ) / Fintype.card c.supp := by
        simp [div_eq_mul_inv]
      _ ≤ _ := sum_le_sum fun v _ => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hdeg v)
  calc
    (Nat.card G.ConnectedComponent : ℝ) = ∑ _ : G.ConnectedComponent, (1 : ℝ) := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ c : G.ConnectedComponent, ∑ v : c.supp, (1 : ℝ) / (G.degree v.val + 1) :=
      sum_le_sum fun c _ => one c
    _ = _ := by
      rw [← Fintype.sum_sigma (f := fun v : Σ c : G.ConnectedComponent, c.supp =>
        (1 : ℝ) / (G.degree v.2.val + 1))]
      exact Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent.symm _ _ (by
        intro v
        rfl)

/-- At the sampling probability in Theorem 2.3, the probability of missing a closed
neighborhood of size `k + 1` is at most the reciprocal of that size. -/
theorem miss_closedNeighborhood (k : ℕ) :
    (1 - Real.log (k+1) / (k+1))^(k+1) ≤ (1 : ℝ) / (k+1) := by
  let a : ℝ := (k : ℝ)+1
  let p := Real.log a / a
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : p ≤ 1 := by
    apply (div_le_iff₀ ha).mpr
    have := Real.log_le_sub_one_of_pos ha
    linarith
  calc
    (1-p)^(k+1) ≤ (Real.exp (-p))^(k+1) := pow_le_pow_left₀ (sub_nonneg.mpr hp)
      (by linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp (-Real.log a) := by
      rw [← Real.exp_natCast_mul, Nat.cast_add, Nat.cast_one]
      congr 1
      dsimp [p]
      change a * -(Real.log a / a) = -Real.log a
      field_simp
    _ = 1 / a := by rw [Real.exp_neg, Real.exp_log ha, one_div]

/-- The reciprocal-degree contribution for a vertex selected independently
with probability `p`. The binomial expectation accounts for its selected neighbors. -/
theorem selected_reciprocal_le (k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    p * (∑ i ∈ range (k+1), (k.choose i : ℝ) * p^i * (1-p)^(k-i) / (i+1)) ≤
      1 / (k+1) := by
  rw [binomial_reciprocal k p hp]
  have hden : (0 : ℝ) < (k+1)*p := mul_pos (by positivity) hp
  apply (le_div_iff₀ (show (0 : ℝ) < k+1 by positivity)).mpr
  have h : 0 ≤ (1-p)^(k+1) := pow_nonneg (sub_nonneg.mpr hp1) _
  calc
    p * ((1-(1-p)^(k+1)) / ((k+1)*p)) * (k+1) = 1-(1-p)^(k+1) := by
      field_simp
    _ ≤ 1 := by linarith

/-- The component-merging test in Alon's Lemma 3.1. If there are too many
components in the induced graph, some outside vertex touches two of them.
Otherwise the closed neighborhoods of chosen component representatives are disjoint. -/
theorem exists_adjacent_to_two_components {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Set V) {k : ℕ} (hmin : ∀ v, k ≤ G.degree v)
    (hcount : Fintype.card V < (k+1) * Nat.card (G.induce D).ConnectedComponent) :
    ∃ x ∉ D, ∃ u v : D, G.Adj x u.val ∧ G.Adj x v.val ∧ ¬ (G.induce D).Reachable u v := by
  classical
  let H := G.induce D
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  by_contra! hnone
  let r (c : H.ConnectedComponent) : D := c.nonempty_supp.choose
  have hr (c : H.ConnectedComponent) : H.connectedComponentMk (r c) = c :=
    c.nonempty_supp.choose_spec
  let N (c : H.ConnectedComponent) : Finset V :=
    insert (r c).val (G.neighborFinset (r c).val)
  have hdisj : ((univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint N := by
    intro c _ c' _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hside (j : H.ConnectedComponent) (hj : x ∈ N j) :
        x = (r j).val ∨ G.Adj x (r j).val := by
      rcases mem_insert.mp hj with h | h
      · exact .inl h
      · exact .inr ((G.mem_neighborFinset _ _).mp h).symm
    have hreach : H.Reachable (r c) (r c') := by
      by_cases hD : x ∈ D
      · have rch (j : H.ConnectedComponent) (hj : x ∈ N j) : H.Reachable ⟨x,hD⟩ (r j) := by
          rcases hside j hj with h | h
          · have heq : (⟨x,hD⟩ : D) = r j := Subtype.ext h
            rw [heq]
          · exact (show H.Adj ⟨x,hD⟩ (r j) from h).reachable
        exact (rch c hx).symm.trans (rch c' hx')
      · have hadd (j : H.ConnectedComponent) (hj : x ∈ N j) : G.Adj x (r j).val :=
          (hside j hj).resolve_left (fun he => hD (he ▸ (r j).property))
        exact hnone x hD (r c) (r c') (hadd c hx) (hadd c' hx')
    exact hne ((hr c).symm.trans (Quot.sound hreach) |>.trans (hr c'))
  have hle : (k+1) * Fintype.card H.ConnectedComponent ≤ Fintype.card V := by
    calc
      (k+1) * Fintype.card H.ConnectedComponent = ∑ _ : H.ConnectedComponent, (k+1) := by
        simp [mul_comm]
      _ ≤ ∑ c : H.ConnectedComponent, (N c).card := sum_le_sum fun c _ => by
        simp only [N, card_insert_of_notMem (G.notMem_neighborFinset_self _),
          G.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (hmin _) 1
      _ = (Finset.univ.biUnion N).card := by
        exact (card_biUnion hdisj).symm
      _ ≤ _ := card_le_univ _
  exact hcount.not_ge (by simpa only [H, ← Nat.card_eq_fintype_card] using hle)

end ManyLeaves.Literature.Alon
