module

public import ManyLeaves.External.Domination
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section
namespace ManyLeaves.Literature

/-- Caro–West–Yuster, Theorem 1.1 (`intro:cwy`), in the asymptotic form quoted in v1.
The minimum degree threshold depends only on the relative error. -/
theorem CaroWestYuster.connectedDomination :
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ {n d : ℕ}, d₀ ≤ d →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
        (∀ v, d ≤ G.degree v) →
        ∃ D : Finset (Fin n), IsConnectedDominating G D ∧
          (D.card : ℝ) ≤ (1 + ε) * (Real.log (d + 1) / (d + 1)) * n :=
  by sorry

end ManyLeaves.Literature
