module
public import Mathlib.Data.Rat.Floor
public import ManyLeaves.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
namespace ManyLeaves

theorem c_nonneg (d i : ℕ) : 0 ≤ c d i := by unfold c; positivity
theorem kappa_nonneg (d i : ℕ) : 0 ≤ kappa d i := by cases i <;> unfold kappa <;> positivity

theorem eta_den_pos (d i : ℕ) : 0 < 1 + c d i + kappa d i := by
  linarith only [c_nonneg d i, kappa_nonneg d i]

theorem eta_balance (d i : ℕ) :
    (1 + c d (i + 1) + kappa d (i + 1)) * eta d (i + 1) = (1 + c d i + kappa d (i + 1)) * eta d i := by
  rw [eta, mul_comm, div_mul_cancel₀ _ (eta_den_pos d (i + 1)).ne']

theorem eta_zero_balance (d : ℕ) : (1 + c d 0 + kappa d 0) * eta d 0 = 1 := by
  rw [eta, mul_comm, div_mul_cancel₀ _ (eta_den_pos d 0).ne']

/-- Equation of Theorem 7 for stage i + 1. The range indexes j = 1,..., i. -/
theorem eta_paper_recurrence (d i : ℕ) :
    eta d (i + 1) = (1 + (kappa d 1 - kappa d 0) * eta d 0 +
      ∑ j ∈ range i, (kappa d (j + 2) - kappa d (j + 1)) * eta d (j + 1)) /
      (1 + c d (i + 1) + kappa d (i + 1)) := by
  apply (eq_div_iff (eta_den_pos d _).ne').mpr
  induction i with
  | zero =>
    simp only [sum_range_zero, add_zero]
    linarith only [eta_balance d 0, eta_zero_balance d]
  | succ i ih =>
    rw [sum_range_succ]
    linarith only [eta_balance d (i + 1), ih]

theorem kappa_step {d i : ℕ} (hd : 3 ≤ d) (hi : i + 1 ≤ lastStage d) :
    kappa d i ≤ kappa d (i + 1) := by
  have hp (j : ℕ) (hj : j ≤ lastStage d) : 0 < outsideCap d j := by
    unfold lastStage outsideCap aDelta at *; omega
  cases i with
  | zero =>
    have h : 3 * outsideCap d 1 ≤ 2 * (d - 2) := by unfold outsideCap aDelta; omega
    have h₁ : 0 < d - 2 := by omega
    apply (div_le_div_iff₀ (by exact_mod_cast h₁) (by exact_mod_cast hp 1 hi)).mpr
    exact_mod_cast h
  | succ i =>
    have h : outsideCap d (i + 2) ≤ outsideCap d (i + 1) := by unfold outsideCap aDelta; omega
    exact div_le_div_of_nonneg_left (by decide) (by exact_mod_cast hp _ hi) (by exact_mod_cast h)

end ManyLeaves
