module

public import ManyLeaves.External.SpanningTree

@[expose] public section
namespace ManyLeaves.Literature.Simarova

/-- **Simarova** (`ext:sim6`). The original result assumes minimum degree exactly six. -/
def DegreeSixBound (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → G.minDegree = 6 →
    HasLeafBound G ((11 / 21 : ℚ) * Fintype.card V)

end ManyLeaves.Literature.Simarova
