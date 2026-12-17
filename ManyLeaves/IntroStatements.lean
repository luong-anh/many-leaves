module

public import ManyLeaves.Extremal
public import ManyLeaves.External.Alon.ConnectedDomination
public import ManyLeaves.External.AlonWormald.RandomRegular
public import ManyLeaves.External.CaroWestYuster.ConnectedDomination
public import ManyLeaves.External.GriggsWu.Bounds
public import ManyLeaves.External.KleitmanWest.Bounds
public import ManyLeaves.External.Simarova.Bound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

public section
open Finset SimpleGraph
namespace ManyLeaves.Paper

/-- The uniform guarantee exists and is greatest on feasible graph orders. -/
theorem guarantee_iff {n d m : ℕ} (hn : d < n) :
    m ≤ guaranteedLeaves n d ↔ GuaranteesLeaves n d m := by
  classical
  constructor
  · intro hm G _ hc hd
    obtain ⟨T, hs, ht, hl⟩ := guaranteedLeaves_spec n d G hc hd
    exact ⟨T, hs, ht, hm.trans hl⟩
  · intro h
    let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨T, _, _, hm⟩ := h ⊤ SimpleGraph.connected_top (fun v => by simp; omega)
    exact Nat.le_findGreatest (hm.trans (by simpa using card_le_univ (leaves T))) h

/-- The paper's extremal identity (`intro:domination`) in threshold form.
The domain excludes the two-vertex case. -/
theorem intro_domination {n d k : ℕ} (hn : 3 ≤ n) (_hd : d < n) (hk : k ≤ n) :
    n - guaranteedLeaves n d ≤ k ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
        (∀ v, d ≤ G.degree v) → ∃ D, ConnectedDominating G D ∧ D.card ≤ k :=
  connected_domination_threshold hn hk

/-- The threshold identity is attained by some feasible graph
(`intro:domination`). Its minimum connected dominating-set size realizes the
worst case over the given graph class. -/
theorem domination_attained {n d : ℕ} (hn : 3 ≤ n) (hd : d < n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧
      (∀ v, d ≤ G.degree v) ∧
      (∃ D, ConnectedDominating G D ∧ D.card = n - guaranteedLeaves n d) ∧
      (∀ D, ConnectedDominating G D → n - guaranteedLeaves n d ≤ D.card) := by sorry

/-- Exact-degree reduction for applying a minimum-degree guarantee to graphs
whose minimum degree is at least the cited value. -/
theorem exactMinimumSpanningSubgraph {n d : ℕ} (_hd : 3 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.Connected ∧ H.minDegree = d := by sorry

/-- Linial's conjecture at a fixed degree (`intro:linial`). The additive constant
is chosen before the order of the graph. -/
def LinialAt (d : ℕ) : Prop :=
  ∃ c : ℚ, ∀ n : ℕ, d < n →
    (((d : ℚ) - 2) / (d + 1)) * n + c ≤ (guaranteedLeaves n d : ℚ)

/-- The cited small-degree results settle Linial's conjecture in degrees 3–5. -/
theorem linial_small {d : ℕ} (hd : 3 ≤ d) (h5 : d ≤ 5) : LinialAt d := by sorry

/-- Failure of Linial's conjecture for every sufficiently large minimum degree
(`intro:failure`). -/
theorem linial_failure : ∃ d₀ : ℕ, ∀ d ≥ d₀, ¬ LinialAt d := by sorry

/-- Inheriting the Simarova guarantee (`intro:inherited`). -/
theorem simarova_inherited {n d : ℕ} (hd : 6 ≤ d) (hn : d < n) :
    (11 / 21 : ℚ) * n ≤ (guaranteedLeaves n d : ℚ) := by sorry

/-- The cited domination bound of Alon gives an explicit leaf ratio
(`intro:best-known`). -/
theorem alon_leaf_ratio {n d : ℕ} (hd : 3 ≤ d) (hn : d < n) :
    (1 - (Real.log (d + 1) + 4) / (d + 1)) * n + 2 ≤
      (guaranteedLeaves n d : ℝ) := by sorry

/-- The earlier Alon coefficient already exceeds 11/21 at degree thirteen
(`intro:best-known`). -/
theorem alon_degree13 : (11 / 21 : ℝ) < 1 - (Real.log 14 + 4) / 14 := by
  have h : Real.log 14 < (8 / 3 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

namespace Complexity

/-- Self-delimiting binary input for a verifier on an instance and a certificate. -/
def encodePair (x : List Bool × List Bool) : List Bool :=
  List.replicate x.1.length true ++ false :: (x.1 ++ x.2)

/-- The usual polynomial-time verifier definition of NP for binary languages. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (p : Polynomial ℕ) (accept : List Bool × List Bool → Bool),
    PolynomialTime encodePair (fun b => [b]) accept ∧
    ∀ x, x ∈ L ↔ ∃ y, y.length ≤ p.eval x.length ∧ accept (x,y) = true

/-- The degree-four maximum leaf decision problem of Garey–Johnson ND2.
A unary target suffices because no valid target exceeds the order. -/
def leafDecision4 : Set (List Bool) :=
  {x | ∃ (n : ℕ) (G : AdjMatrix n) (k : ℕ),
    x = encodeMatrix ⟨n, G⟩ ++ List.replicate k true ∧ k ≤ n ∧
    (∀ v, G.toSimpleGraph.degree v = 4) ∧
    ∃ T : G.toSimpleGraph.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧ k ≤ (leaves T).card}

/-- Garey–Johnson ND2 (`intro:hardness`), polynomial many-one NP-hardness
of the threshold problem on 4-regular graphs. -/
theorem degreeFourHard :
    ∀ L, InNP L → ∃ f : List Bool → List Bool,
      PolynomialTime id id f ∧
      ∀ x, x ∈ L ↔ f x ∈ leafDecision4 := by sorry

end Complexity
end ManyLeaves.Paper
