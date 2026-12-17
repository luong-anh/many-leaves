module

public import ManyLeaves.External.SpanningTree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace ManyLeaves.Literature

open scoped Classical

/-- The finite sample space for a uniform simple regular graph on labeled vertices. -/
noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => ∀ v, G.degree v = d

/-- Large non-leaf counts in random regular graphs (`intro:random`). Fix a
sufficiently large degree before taking the order to infinity along admissible sizes.
The estimate is attributed in v1 to Alon's probabilistic method. A source stating the
random regular form is Alon–Wormald, *High degree graphs contain large-star factors*. -/
theorem randomNonleaves :
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ α : ℝ, 0 < α →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, d < n → Even (n * d) →
        (1 - α) * ((regularGraphs n d).card : ℝ) ≤
          (((regularGraphs n d).filter fun G => ∀ F : SimpleGraph (Fin n), F ≤ G →
            F.IsTree → (1 - ε) * (Real.log (d + 1) / (d + 1)) * n ≤
              (n : ℝ) - leafCount F).card : ℝ) := by
  classical
  exact (by sorry)

end ManyLeaves.Literature
