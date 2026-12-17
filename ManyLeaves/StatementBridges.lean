module

public import ManyLeaves.Extremal
public import ManyLeaves.External.Domination
public import ManyLeaves.External.SpanningTree

public section
open Finset SimpleGraph
namespace ManyLeaves.Paper

/-- A tree on all ambient vertices and a spanning bundled subgraph have the same
degree-one count. -/
theorem leafBound_iff_subgraph {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℚ) :
    Literature.HasLeafBound G q ↔
      ∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧ q ≤ ((leaves T).card : ℚ) := by
  classical
  constructor
  · rintro ⟨F, hFG, htree, hleaf⟩
    let T := G.toSubgraph F hFG
    have hs := toSubgraph.isSpanning F hFG
    refine ⟨T, hs, (T.spanningCoeEquivCoeOfSpanning hs).isTree_iff.mp htree, ?_⟩
    have eq : leaves T = univ.filter (fun v => F.degree v = 1) := by
      ext v
      simp [leaves, T, G.degree_toSubgraph F hFG]
    simpa [Literature.leafCount, eq] using hleaf
  · rintro ⟨T, hs, htree, hleaf⟩
    refine ⟨T.spanningCoe, T.spanningCoe_le, (T.spanningCoeEquivCoeOfSpanning hs).isTree_iff.mpr htree, ?_⟩
    simpa only [Literature.leafCount, Subgraph.degree_spanningCoe, leaves] using hleaf

/-- A graph isomorphism preserves degrees. -/
theorem iso_degree {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : G.degree v = H.degree (e v) := by
  rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.mapNeighborSet v)

/-- Relabeling a graph preserves degree-one counts. -/
theorem iso_leafCount {V W : Type*} [Fintype V] [Fintype W]
    {F : SimpleGraph V} {H : SimpleGraph W} (e : F ≃g H) :
    Literature.leafCount F = Literature.leafCount H := by
  classical
  let L := (univ : Finset V).filter fun v => F.degree v = 1
  let M := (univ : Finset W).filter fun w => H.degree w = 1
  have hm : L.map e.toEquiv.toEmbedding = M := by
    ext w
    simp only [L, M, mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (iso_degree e v).symm.trans hv
    · intro hw
      refine ⟨e.symm w, ?_, by simp⟩
      simpa using (iso_degree e (e.symm w)).trans (by simpa using hw)
  change L.card = M.card
  rw [← card_map (f := e.toEquiv.toEmbedding) (s := L), hm]

private theorem iso_leafBound_forward {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {q : ℚ} :
    Literature.HasLeafBound G q → Literature.HasLeafBound H q := by
  rintro ⟨T, hTG, ht, hl⟩
  let S := T.map e.toEquiv.toEmbedding
  have hS : S ≤ H := by
    intro u v huv
    rcases huv with ⟨_, a,b,hab,rfl,rfl⟩
    exact e.map_adj_iff.mpr (hTG hab)
  let tIso : T ≃g S := SimpleGraph.Iso.map e.toEquiv T
  exact ⟨S, hS, tIso.isTree_iff.mp ht, by rwa [← iso_leafCount tIso]⟩

/-- Relabeling preserves the existence of a spanning tree meeting a specified bound. -/
theorem iso_leafBound {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (q : ℚ) :
    Literature.HasLeafBound G q ↔ Literature.HasLeafBound H q :=
  ⟨iso_leafBound_forward e, iso_leafBound_forward e.symm⟩

/-- The core-based definition of a connected dominating set agrees with connectivity
of its induced graph and closed-neighborhood domination. -/
theorem connectedDominating_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Finset (Fin n)) :
    ConnectedDominating G D ↔ Literature.IsConnectedDominating G D := by
  simp only [ConnectedDominating, Literature.IsConnectedDominating, mem_covered, and_congr_left_iff]
  intro _
  constructor
  · rintro ⟨r, hc⟩
    let H : SimpleGraph (Fin n) := {
      Adj u v := u ∈ D ∧ v ∈ D ∧ G.Adj u v
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.2.2⟩ }
    let f : H →g G.induce (D : Set (Fin n)) := {
      toFun v := if hv : v ∈ D then ⟨v, hv⟩ else ⟨r, hc.root_mem⟩
      map_rel' := by
        intro u v h
        have hu : u ∈ D := h.1
        have hv : v ∈ D := h.2.1
        rw [dite_eq_left hu, dite_eq_left hv]
        exact h.2.2 }
    have reaches (v : (D : Set (Fin n))) :
        (G.induce (D : Set (Fin n))).Reachable ⟨r, hc.root_mem⟩ v := by
      have h := (hc.reach H (fun _ hu _ hv ha => ⟨hu, hv, ha⟩) v v.property).map f
      simpa [f, dite_eq_left hc.root_mem, dite_eq_left v.property] using h
    rw [connected_iff_exists_forall_reachable]
    exact ⟨⟨r, hc.root_mem⟩, reaches⟩
  · intro h
    obtain ⟨r⟩ := h.nonempty
    refine ⟨r, r.property, fun H hH v hv => ?_⟩
    let f : G.induce (D : Set (Fin n)) →g H := {
      toFun u := u
      map_rel' := fun {u v} ha => hH u u.property v v.property ha }
    exact (h r ⟨v, hv⟩).map f

end ManyLeaves.Paper
