module

public import ManyLeaves.External.SpanningTree

public section
namespace ManyLeaves.Literature.GriggsWu

/-- **Griggs–Wu** (`ext:gw5`). A connected simple graph of minimum degree five
has a spanning tree with at least half its order plus two leaves. -/
theorem degreeFive {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : G.minDegree = 5) :
    HasLeafBound G ((Fintype.card V : ℚ) / 2 + 2) := by sorry

end ManyLeaves.Literature.GriggsWu
