module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Rat.Floor

/-! # Spanning trees with many leaves

Theorem 1 uses Boolean adjacency matrices on the labels `0, …, n - 1`. An input is
the order in unary, a false separator, and the row-major matrix. The tree output is
just the row-major matrix of order given by the input. The polynomial bound is in
the input bit length and uses a single finite-alphabet machine at all orders.

Theorem 7 describes the algorithm by legal traces. The core records vertices
already expanded. Its closed neighborhood is the current tree's vertex set.
The expansion list begins with the maximum-degree root and is stored newest
first. Replaying it starts from the singleton root and joins each fresh neighbor
to the expanding vertex. Each stage ends when no extension is available. The
last step attaches every remaining vertex to a chosen adjacent leaf.

Leaves have degree one in the tree. The numbered stages begin at zero.
All coefficients and comparisons use exact rationals.
-/

-- BEGIN SHARED DEFINITIONS
@[expose] public section
open SimpleGraph Finset
namespace ManyLeaves

/-- Last stage, the ceiling of (2δ − 7) / 3 on the recurrence domain d ≥ 3. -/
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

/-- Adjacent-stage form of Theorem 7. The compared recurrence theorem gives its sum form. -/
def eta (d : ℕ) : ℕ → ℚ
  | 0 => 1 / (1 + c d 0 + kappa d 0)
  | i + 1 => (1 + c d i + kappa d (i + 1)) * eta d i / (1 + c d (i + 1) + kappa d (i + 1))

/-- A finite simple graph on `Fin n` represented by a symmetric, irreflexive
Boolean adjacency matrix. -/
structure AdjMatrix (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

def AdjMatrix.toSimpleGraph {n : ℕ} (M : AdjMatrix n) : SimpleGraph (Fin n) where
  Adj u v := M.adj u v = true
  symm := ⟨fun _ _ h => by rwa [M.symm]⟩
  loopless := ⟨fun v h => by rw [M.loopless] at h; exact Bool.false_ne_true h⟩

instance {n : ℕ} (M : AdjMatrix n) : DecidableRel M.toSimpleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (M.adj u v = true))

/-- Matrix entries in lexicographic order of their row and column indices. -/
def AdjMatrix.bits {n : ℕ} (M : AdjMatrix n) : List Bool :=
  (List.finRange n).flatMap fun u => (List.finRange n).map (M.adj u)

/-- A single input type for all graph orders, including zero (an invalid input to Theorem 1). -/
abbrev MatrixInput := Σ n : ℕ, AdjMatrix n

/-- Unary order followed by a false delimiter and the matrix bits. -/
def encodeMatrix (input : MatrixInput) : List Bool :=
  List.replicate input.1 true ++ false :: input.2.bits

/-- Polynomial-time computation with a finite alphabet on every machine stack. -/
def PolynomialTime {A B : Type} (encodeInput : A → List Bool) (encodeOutput : B → List Bool)
    (f : A → B) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime encodeInput encodeOutput f,
    ∀ k : machine.tm.K, Finite (machine.tm.Γ k)

/-- The witnesses for the paper's three extension rules, in expansion order. -/
inductive Move (V : Type*)
  | e1 (leaf next : V)
  | e2 (leaf : V)
  | e3 (leaf next last : V)

/-- Expansion order is stored in reverse for constant-time insertion. -/
structure SearchState (V : Type*) where
  core : Finset V
  order : List V

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Ambient vertices of degree one in the subgraph. -/
noncomputable def leaves (T : G.Subgraph) : Finset V := by
  classical exact univ.filter fun v => T.degree v = 1

/-- Closed neighborhood. For a core of expanded vertices this is the covered tree vertex set. -/
def covered (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Finset V :=
  C ∪ univ.filter (fun v => ∃ u ∈ C, G.Adj u v)

def freshNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (w : V) : Finset V :=
  G.neighborFinset w \ covered G C

def Move.Legal (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (a b : ℕ) (zero : Bool) : Move V → Prop
  | .e1 l w => l ∈ covered G C ∧ w ∉ covered G C ∧ G.Adj l w ∧
      a < (freshNeighbors G C w).card
  | .e2 l => l ∈ covered G C ∧ b < (freshNeighbors G C l).card
  | .e3 l u w => zero = true ∧ l ∈ covered G C ∧ G.Adj l u ∧ G.Adj u w ∧
      w ∉ covered G (covered G C)

def SearchState.expand (S : SearchState V) (v : V) : SearchState V :=
  ⟨insert v S.core, v :: S.order⟩

def Move.apply (S : SearchState V) : Move V → SearchState V
  | .e1 l w => (S.expand l).expand w
  | .e2 l => S.expand l
  | .e3 l u w => ((S.expand l).expand u).expand w

/-- Each pair represents an edge from a parent to a child. -/
def outputGraph (E : Finset (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u,v) ∈ E ∨ (v,u) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (E : Finset (V × V)) : DecidableRel (outputGraph E).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- The edges give a spanning tree of `G` whose number of leaves satisfies `bound`. -/
abbrev SpanningTreeWithLeaves (G : SimpleGraph V) (edges : Finset (V × V)) (bound : ℕ → Prop) : Prop :=
  ∃ hle : outputGraph edges ≤ G,
    let T := G.toSubgraph (outputGraph edges) hle
    T.IsSpanning ∧ T.coe.IsTree ∧ bound (leaves T).card

structure PartialTree (V : Type*) where
  seen : Finset V
  edges : Finset (V × V)

def PartialTree.add (T : PartialTree V) (S : Finset V) (parent : V → V) : PartialTree V :=
  ⟨T.seen ∪ S, T.edges ∪ S.image (fun v => (parent v,v))⟩

def PartialTree.expand (G : SimpleGraph V) [DecidableRel G.Adj] (T : PartialTree V) (u : V) :=
  T.add (G.neighborFinset u \ T.seen) (fun _ => u)

def replay (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : List V → PartialTree V
  | [] => ⟨{r}, ∅⟩
  | v :: rest => (replay G r rest).expand G v

/-- The paper's Y, including leaves whose expansion found no new children. -/
def PartialTree.leafSet (T : PartialTree V) : Finset V :=
  T.seen.filter fun v => (outputGraph T.edges).degree v = 1

namespace Paper

abbrev outside (T : PartialTree V) := univ \ T.seen
abbrev nz (G : SimpleGraph V) [DecidableRel G.Adj] (T : PartialTree V) (v : V) :=
  G.neighborFinset v \ T.seen
abbrev tree (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (s : SearchState V) :=
  replay G r s.order

/-- A legal sequence in one stage, with its number of extensions. -/
inductive Extensions (G : SimpleGraph V) [DecidableRel G.Adj] (d i : ℕ) :
    SearchState V → SearchState V → ℕ → Prop
  | nil (s) : Extensions G d i s s 0
  | cons {s t : SearchState V} {k : ℕ} {m : Move V} : m.Legal G s.core (outsideCap d i) (beta d i) (i == 0) →
      Extensions G d i (m.apply s) t k → Extensions G d i s t (k + 1)

/-- Endpoints for any choices of legal moves. At each endpoint all applicable moves are exhausted. -/
structure Trace (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (d : ℕ)
    (state : ℕ → SearchState V) : Prop where
  maxDegree : ∀ v, G.degree v ≤ G.degree r
  initial : ∃ k, Extensions G d 0 ⟨{r}, [r]⟩ (state 0) k
  next : ∀ i, i + 1 ≤ lastStage d → ∃ k, Extensions G d (i+1) (state i) (state (i+1)) k
  exhausted : ∀ i, i ≤ lastStage d → ∀ m : Move V,
    ¬ m.Legal G (state i).core (outsideCap d i) (beta d i) (i == 0)

/-- Admissible final parent choices, restricted to vertices outside the final tree. -/
def Parents (G : SimpleGraph V) [DecidableRel G.Adj] (T : PartialTree V) (p : V → V) : Prop :=
  ∀ w ∈ outside T, p w ∈ T.leafSet ∧ G.Adj (p w) w

/-- A complete Section 2 output, for any legal order of extensions and choice of
an adjacent leaf for each vertex outside the final stage tree. -/
def IsOutput (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (edges : Finset (V × V)) : Prop :=
  ∃ (r : V) (s : ℕ → SearchState V) (p : V → V),
    Trace G r d s ∧
    let T := tree G r (s (lastStage d))
    Parents G T p ∧ edges = (T.add (outside T) p).edges

end Paper
end ManyLeaves
end
-- END SHARED DEFINITIONS

public section
open Finset SimpleGraph ManyLeaves

namespace ManyLeavesChallenge

/-- **Theorem 1** (`thm:7`). One polynomial-time machine works for every input order.
On a connected graph of minimum degree at least seven its output is the row-major matrix
of a spanning tree with at least 25200/46189 times the order in leaves. -/
theorem theorem1 :
    ∃ f : MatrixInput → List Bool,
      PolynomialTime encodeMatrix id f ∧
      ∀ (n : ℕ) (G : AdjMatrix n), G.toSimpleGraph.Connected →
        (∀ v, 7 ≤ G.toSimpleGraph.degree v) →
        ∃ T : AdjMatrix n, f ⟨n, G⟩ = T.bits ∧ T.toSimpleGraph ≤ G.toSimpleGraph ∧
          T.toSimpleGraph.IsTree ∧
          25200 * n ≤ 46189 * (univ.filter fun v => T.toSimpleGraph.degree v = 1).card :=
  by sorry

/-- **Theorem 7** (`thm:main`). The stage algorithm has an output for each admissible input.
Every output is a spanning tree with at least the last coefficient times the order in leaves.
In particular this is a uniform lower bound over all admissible graphs of the given order. -/
theorem theorem7 {n d : ℕ} (hd : 7 ≤ d) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    (∃ edges, Paper.IsOutput G d edges) ∧
    ∀ edges, Paper.IsOutput G d edges →
      SpanningTreeWithLeaves G edges (fun l => eta d (lastStage d) * n ≤ (l : ℚ)) :=
  by sorry

/-- The coefficients used in Theorem 7 obey the printed sum recurrence. -/
theorem coefficient_recurrence {d : ℕ} (hd : 7 ≤ d) :
    eta d 0 = 1 / (1 + 3 / ((d : ℚ) - 2) + c d 0) ∧
    ∀ i, 1 ≤ i → i ≤ lastStage d →
      eta d i = (1 + (kappa d 1 - 3 / ((d : ℚ) - 2)) * eta d 0 +
        ∑ j ∈ Ico 1 i, (kappa d (j+1) - kappa d j) * eta d j) / (1 + c d i + kappa d i) :=
  by sorry

/-- The last coefficient in degree seven agrees with the fraction in Theorem 1. -/
theorem coefficient_seven : eta 7 (lastStage 7) = 25200 / 46189 := by sorry

end ManyLeavesChallenge
