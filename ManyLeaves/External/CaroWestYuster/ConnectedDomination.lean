module

public import ManyLeaves.External.Alon.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace ManyLeaves.Literature

/-- Caro–West–Yuster, Theorem 1.1 (`intro:cwy`), in the asymptotic form quoted in v1.
The minimum degree threshold depends only on the relative error. -/
def CaroWestYuster.ConnectedDominationBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ {n d : ℕ}, d₀ ≤ d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      (∀ v, d ≤ G.degree v) →
      ∃ D : Finset (Fin n), IsConnectedDominating G D ∧
        (D.card : ℝ) ≤ (1 + ε) * (Real.log (d + 1) / (d + 1)) * n

/-- The asymptotic estimate follows from Alon's explicit bound. The threshold
ensures that the logarithm absorbs the additive constant 4 in its numerator. -/
theorem CaroWestYuster.connectedDomination : ConnectedDominationBound := by
  intro ε hε
  refine ⟨max 3 ⌈Real.exp (4 / ε)⌉₊, ?_⟩
  intro n d hd G _ hc hmin
  obtain ⟨D, hD, hbound⟩ := Alon.bound G ((le_max_left _ _).trans hd) hc hmin
  refine ⟨D, hD, ?_⟩
  simp only [Fintype.card_fin] at hbound
  have hlog : 4 / ε ≤ Real.log ((d : ℝ) + 1) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr <|
      (Nat.le_ceil _).trans <|
        (by exact_mod_cast (le_max_right 3 ⌈Real.exp (4 / ε)⌉₊).trans hd :
          (⌈Real.exp (4 / ε)⌉₊ : ℝ) ≤ d).trans (le_add_of_nonneg_right zero_le_one)
  have h4 : (4 : ℝ) ≤ Real.log ((d : ℝ) + 1) * ε := (div_le_iff₀ hε).mp hlog
  have hn : Real.log ((d : ℝ) + 1) + 4 ≤ (1 + ε) * Real.log ((d : ℝ) + 1) := by
    linarith only [h4, mul_comm ε (Real.log ((d : ℝ) + 1))]
  calc
    (D.card : ℝ) ≤ n * (Real.log (d+1) + 4) / (d+1) := by linarith only [hbound]
    _ ≤ n * ((1 + ε) * Real.log (d+1)) / (d+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)
    _ = _ := by ring

end ManyLeaves.Literature
