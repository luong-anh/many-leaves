module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import ManyLeaves.External.Domination
public import ManyLeaves.External.Alon.Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace ManyLeaves.Literature

/-- Alon, *Spanning trees with few non-leaves*, Theorem 2.3. -/
def Alon.ConnectedDominationBound (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ∀ {d : ℕ},
    3 ≤ d → G.Connected → (∀ v, d ≤ G.degree v) →
    ∃ D : Finset V, IsConnectedDominating G D ∧
      (D.card : ℝ) ≤ (Fintype.card V : ℝ) * (Real.log (d + 1) + 4) / (d + 1) - 2

namespace Alon

open Finset SimpleGraph

/-- The sampling conclusion used in Theorem 2.3. A selected set is completed
to a dominating set by including every vertex that the selection misses. -/
def SampledDominatingSet (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    3 ≤ d → G.Connected → (∀ v, d ≤ G.degree v) →
      ∃ D : Finset V, (∀ w, w ∈ D ∨ ∃ v ∈ D, G.Adj v w) ∧
        (D.card : ℝ) + (∑ v : (D : Set V),
          (1 : ℝ) / ((G.induce (D : Set V)).degree v + 1)) ≤
        (Fintype.card V : ℝ) * (Real.log (d+1) + 3) / (d+1)

/-- A linear upper bound for the extension cost in Alon's Lemma 3.1.
Above `n / (d+1)` components a single vertex merges components; below that
threshold the general two-vertices-per-merge argument suffices. -/
def ConnectDominatingSet (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    3 ≤ d → G.Connected → (∀ v, d ≤ G.degree v) →
      ∀ D : Finset V, (∀ w, w ∈ D ∨ ∃ v ∈ D, G.Adj v w) →
        ∃ C : Finset V, IsConnectedDominating G C ∧
          (C.card : ℝ) + 2 ≤ (D.card : ℝ) +
            (Nat.card (G.induce (D : Set V)).ConnectedComponent : ℝ) +
            (Fintype.card V : ℝ) / (d+1)

/-- Alon's bound follows from the sampling estimate and the linear
extension-cost bound via Lemma 3.3. The affine estimate on extension cost
gives the same final constant as the supporting line used in Theorem 2.3. -/
theorem connectedDomination {V : Type*} [Fintype V]
    (sample : SampledDominatingSet V) (connect : ConnectDominatingSet V) :
    ConnectedDominationBound V := by
  intro G _ d hd hc hmin
  obtain ⟨D, hD, hsample⟩ := sample G d hd hc hmin
  obtain ⟨C, hC, hcost⟩ := connect G d hd hc hmin D hD
  have hcomponents := components_le_sum_reciprocal (G.induce (D : Set V))
  refine ⟨C, hC, ?_⟩
  rw [show (Real.log ((d : ℝ)+1) + 4) = (Real.log (d+1) + 3) + 1 by ring,
    mul_add, add_div, mul_one]
  linarith only [hcomponents, hsample, hcost]

end Alon

end ManyLeaves.Literature
