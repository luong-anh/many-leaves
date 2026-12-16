module
public import ManyLeaves.Recurrence

@[expose] public section
namespace ManyLeaves

/-- Corollary 8, in exact rational arithmetic. -/
theorem degree_seven_stages :
    lastStage 7 = 3 ∧ eta 7 0 = 15 / 34 ∧ eta 7 1 = 105 / 221 ∧
    eta 7 2 = 2625 / 4862 ∧ eta 7 3 = 25200 / 46189 := by decide +kernel

theorem degree_seven_bound_iff (n leaves : ℕ) :
    eta 7 (lastStage 7) * n ≤ (leaves : ℚ) ↔ 25200 * n ≤ 46189 * leaves := by
  rw [degree_seven_stages.1, degree_seven_stages.2.2.2.2, div_mul_eq_mul_div,
    div_le_iff₀ (by decide), mul_comm (leaves : ℚ)]
  exact_mod_cast Iff.rfl

theorem degree_seven_parameters :
    aDelta 7 = 5 ∧
    [beta 7 0, beta 7 1, beta 7 2, beta 7 3] = [2, 2, 1, 1] ∧
    [c 7 0, c 7 1, c 7 2, c 7 3] = [2/3, 1/2, 1/5, 1/6] ∧
    (5455/10000 : ℚ) < eta 7 3 ∧ eta 7 3 < (5456/10000 : ℚ) := by decide +kernel

theorem degree_eight_fraction : eta 8 (lastStage 8) = 399 / 682 := by decide +kernel

/-- The four-decimal column of Corollary 9 in units of 1 / 10000, starting at δ = 7. -/
def printedTable : Vector ℕ 19 := #v[5456, 5850, 6151, 6413, 6644, 6833, 7003, 7158,
  7289, 7410, 7522, 7620, 7711, 7795, 7871, 7943, 8010, 8071, 8128]

/-- Linial's conjectured fractions in the comparison column, in the same units. -/
def conjectureTable : Vector ℕ 19 := #v[6250, 6667, 7000, 7273, 7500, 7692, 7857, 8000,
  8125, 8235, 8333, 8421, 8500, 8571, 8636, 8696, 8750, 8800, 8846]

/-- Rounding to four decimal places, with ties rounded up. -/
def RoundsTo (value : ℚ) (entry : ℕ) : Prop :=
  (entry : ℚ) - 1 / 2 ≤ 10000 * value ∧ 10000 * value < (entry : ℚ) + 1 / 2

instance (value : ℚ) (entry : ℕ) : Decidable (RoundsTo value entry) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Each displayed value is correctly rounded, and every exact bound improves 11 / 21. -/
theorem table_verified (i : Fin 19) :
    let d := i.val + 7
    let bound := eta d (lastStage d)
    RoundsTo bound printedTable[i] ∧ 11 / 21 < bound ∧
      RoundsTo (((d : ℚ) - 2) / (d + 1)) conjectureTable[i] := by
  revert i
  decide +kernel

/-- Remark 10 compares the recurrence with the leading coefficients of the
known bounds in degrees three through six. -/
theorem small_degree_comparison :
    eta 3 (lastStage 3) < 1/4 ∧ eta 4 (lastStage 4) < 2/5 ∧
    eta 5 (lastStage 5) < 1/2 ∧ eta 6 (lastStage 6) < 11/21 := by decide +kernel

private theorem eta_nonneg (d i : ℕ) : 0 ≤ eta d i := by
  induction i with
  | zero =>
    rw [eta]
    have := c_nonneg d 0
    have := kappa_nonneg d 0
    positivity
  | succ i ih =>
    rw [eta]
    have := c_nonneg d i
    have := c_nonneg d (i+1)
    have := kappa_nonneg d (i+1)
    positivity

private theorem eta_mono {d : ℕ} (hd : 7 ≤ d) : Monotone (eta d) := by
  apply monotone_nat_of_le_succ
  intro i
  have hden : 0 < d - outsideCap d i := by unfold outsideCap aDelta; omega
  have hden' : d - outsideCap d i ≤ d - outsideCap d (i+1) := by unfold outsideCap; omega
  have hnum : beta d (i+1) ≤ beta d i := by unfold beta; omega
  have hc : c d (i+1) ≤ c d i := div_le_div₀ (by positivity) (by exact_mod_cast hnum)
    (by exact_mod_cast hden) (by exact_mod_cast hden')
  have he := eta_nonneg d i
  apply le_of_mul_le_mul_left _ (eta_den_pos d (i+1))
  rw [eta_balance]
  exact mul_le_mul_of_nonneg_right (by linarith) he

/-- The exact recurrence coefficients improve the inherited 11/21 for every
degree at least seven, including degrees beyond the printed table. -/
theorem eta_improves_inherited {d : ℕ} (hd : 7 ≤ d) : 11 / 21 < eta d (lastStage d) := by
  by_cases small : d ≤ 25
  · let i : Fin 19 := ⟨d-7,by omega⟩
    have eq : i.val + 7 = d := by dsimp [i]; omega
    simpa only [eq] using (table_verified i).2.1
  have credit (j : ℕ) (hj : j ≤ lastStage d) :
      1 ≤ (1 + c d j + kappa d j) * eta d j := by
    induction j with
    | zero => exact (eta_zero_balance d).ge
    | succ j ih =>
      rw [eta_balance]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_right
        (add_le_add_right (kappa_step (by omega) hj) _) (eta_nonneg d j))
  let j := d / 3
  have hj : j ≤ lastStage d := by unfold j lastStage; omega
  have hc : c d j ≤ 1 / 2 := by
    unfold c
    have hp : 0 < d - outsideCap d j := by unfold outsideCap aDelta; omega
    have hb : 2 * beta d j ≤ d - outsideCap d j := by unfold j beta outsideCap aDelta; omega
    apply (div_le_div_iff₀ (by exact_mod_cast hp) (by decide)).mpr
    simpa [mul_comm] using (Nat.cast_le (α := ℚ)).mpr hb
  have hk : kappa d j ≤ 1 / 3 := by
    have hjpos : 0 < j := by unfold j; omega
    have ha : 6 ≤ outsideCap d j := by unfold j outsideCap aDelta; omega
    cases hj' : j with
    | zero => omega
    | succ k =>
      rw [kappa, ← hj']
      apply (div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < outsideCap d j)) (by decide)).mpr
      have bound : (6 : ℚ) ≤ outsideCap d j := by exact_mod_cast ha
      linarith
  apply lt_of_lt_of_le _ (eta_mono hd hj)
  have h := credit j hj
  have h' := mul_le_mul_of_nonneg_right (show 1+c d j+kappa d j ≤ 11/6 by linarith)
    (eta_nonneg d j)
  linarith

end ManyLeaves
