module

public import ManyLeaves.External.SpanningTree

@[expose] public section
namespace ManyLeaves.Literature.GriggsWu

/-- **Griggs–Wu** (`ext:gw5`). A connected simple graph of minimum degree five
has a spanning tree with at least half its order plus two leaves. -/
def DegreeFiveBound (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → G.minDegree = 5 →
    HasLeafBound G ((Fintype.card V : ℚ) / 2 + 2)

end ManyLeaves.Literature.GriggsWu
