module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import ManyLeaves.External.Domination

public section
namespace ManyLeaves.Literature

variable {V : Type*} [Fintype V]

/-- Alon, *Spanning trees with few non-leaves*, Theorem 2.3. -/
theorem Alon.connectedDomination (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (_hd : 3 ≤ d) (hc : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    ∃ D : Finset V, IsConnectedDominating G D ∧
      (D.card : ℝ) ≤ (Fintype.card V : ℝ) * (Real.log (d + 1) + 4) / (d + 1) - 2 :=
  by sorry

end ManyLeaves.Literature
