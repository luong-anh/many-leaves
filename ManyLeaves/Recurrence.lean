module
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
namespace ManyLeaves

/-- Last stage, the ceiling of (2δ − 7) / 3 for δ ≥ 7. -/
def lastStage (d : ℕ) := (2 * d - 5) / 3
/-- The E1 threshold before subtracting the stage index. -/
abbrev aDelta (d : ℕ) := (2 * d + 1) / 3

/-- Maximum outside degree allowed by E1 at saturation, aδ − i − 1. -/
def outsideCap (d i : ℕ) := aDelta d - i - 1
/-- The ceiling of (2δ − 4 − 3i) / 6 on the valid stage range. -/
def beta (d i : ℕ) := (2 * d + 1 - 3 * i) / 6
def c (d i : ℕ) : ℚ := (beta d i : ℚ) / (d - outsideCap d i : ℕ)
def kappa (d : ℕ) : ℕ → ℚ
  | 0 => 3 / (d - 2 : ℕ)
  | i + 1 => 2 / (outsideCap d (i + 1) : ℚ)

/-- Adjacent-stage form of Theorem 7. See `eta_paper_recurrence` for its sum form. -/
def eta (d : ℕ) : ℕ → ℚ
  | 0 => 1 / (1 + c d 0 + kappa d 0)
  | i + 1 => (1 + c d i + kappa d (i + 1)) * eta d i / (1 + c d (i + 1) + kappa d (i + 1))

theorem c_nonneg (d i : ℕ) : 0 ≤ c d i := by unfold c; positivity
theorem kappa_nonneg (d i : ℕ) : 0 ≤ kappa d i := by cases i <;> unfold kappa <;> positivity

theorem eta_balance (d i : ℕ) :
    (1 + c d (i + 1) + kappa d (i + 1)) * eta d (i + 1) = (1 + c d i + kappa d (i + 1)) * eta d i := by
  have h := c_nonneg d (i + 1)
  have k := kappa_nonneg d (i + 1)
  rw [eta, mul_comm, div_mul_cancel₀ _ (by linarith : 1 + c d (i + 1) + kappa d (i + 1) ≠ 0)]

theorem eta_zero_balance (d : ℕ) : (1 + c d 0 + kappa d 0) * eta d 0 = 1 := by
  have h := c_nonneg d 0
  have k := kappa_nonneg d 0
  rw [eta, mul_comm, div_mul_cancel₀ _ (by linarith : 1 + c d 0 + kappa d 0 ≠ 0)]

/-- Equation of Theorem 7 for stage i + 1. The range indexes j = 1,..., i. -/
theorem eta_paper_recurrence (d i : ℕ) :
    eta d (i + 1) = (1 + (kappa d 1 - kappa d 0) * eta d 0 +
      ∑ j ∈ range i, (kappa d (j + 2) - kappa d (j + 1)) * eta d (j + 1)) /
      (1 + c d (i + 1) + kappa d (i + 1)) := by
  have pos (j : ℕ) : 0 < 1 + c d j + kappa d j := by
    have := c_nonneg d j
    have := kappa_nonneg d j
    linarith
  apply (eq_div_iff (pos _).ne').mpr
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
