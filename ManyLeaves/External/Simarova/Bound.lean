module

public import ManyLeaves.External.SpanningTree

public section
namespace ManyLeaves.Literature.Simarova

/-- **Simarova** (`ext:sim6`). The original result assumes minimum degree exactly six. -/
theorem degreeSix {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : G.minDegree = 6) :
    HasLeafBound G ((11 / 21 : ℚ) * Fintype.card V) := by sorry

end ManyLeaves.Literature.Simarova
