module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
namespace ManyLeaves.Literature

variable {V : Type*}

/-- A connected dominating set in the original graph, with its induced adjacency. -/
def IsConnectedDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  (G.induce (D : Set V)).Connected ∧ ∀ w, w ∈ D ∨ ∃ v ∈ D, G.Adj v w

end ManyLeaves.Literature
