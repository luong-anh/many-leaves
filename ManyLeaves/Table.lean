module
public import ManyLeaves.Recurrence

@[expose] public section
namespace ManyLeaves

/-- Corollary 8, in exact rational arithmetic. -/
theorem degree_seven_stages :
    lastStage 7 = 3 ∧ eta 7 0 = 15 / 34 ∧ eta 7 1 = 105 / 221 ∧
    eta 7 2 = 2625 / 4862 ∧ eta 7 3 = 25200 / 46189 := by decide +kernel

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

end ManyLeaves
