module

public import ManyLeaves.External.Alon.Connect
public import ManyLeaves.External.Alon.Sample

public section
namespace ManyLeaves.Literature.Alon

/-- Alon's Theorem 2.3, *Spanning trees with few non-leaves*. Use the finite
Bernoulli sampling estimate and the affine extension bound at the same
component threshold as the supporting line in Alon's proof. -/
theorem bound {V : Type*} [Fintype V] : ConnectedDominationBound V := by
  classical
  refine connectedDomination sampledDominatingSet ?_
  intro G _ d hd hc hmin D hD
  obtain ⟨C,hC,hcost⟩ := connectDominating G hd hc hmin D hD
  exact ⟨C,hC,hcost.trans (add_le_add_right (min_le_right _ _) _)⟩

end ManyLeaves.Literature.Alon
