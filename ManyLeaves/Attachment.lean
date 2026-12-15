module

public import ManyLeaves.Basic

@[expose] public section
open SimpleGraph Finset
namespace ManyLeaves
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r : V} {C D : Finset V}

private theorem Core.enlarge (hc : Core G r C) (hCD : C ⊆ D) (hD : D ⊆ covered G C) :
    Core G r D := by
  refine ⟨hCD hc.root_mem, ?_⟩
  intro H h v hv
  have old := hc.reach H (fun u hu w hw => h u (hCD hu) w (hCD hw))
  rcases mem_covered.mp (hD hv) with hvC | ⟨u, hu, huv⟩
  · exact old v hvC
  · exact (old u hu).trans (h u (hCD hu) v hv huv).reachable

/-- In a connected dominating core, every outside vertex can be made a leaf simultaneously. -/
theorem tree_of_dominating_core (hc : Core G r C) (hdom : ∀ v, v ∈ covered G C) :
    ∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧ univ \ C ⊆ leaves T := by
  have existsParent (v : V) (hv : v ∉ C) := (mem_covered.mp (hdom v)).resolve_left hv
  let parent (v : V) := if hv : v ∈ C then r else Classical.choose (existsParent v hv)
  have spec (v : V) (hv : v ∉ C) : parent v ∈ C ∧ G.Adj (parent v) v := by
    simpa only [parent, dite_eq_right hv] using Classical.choose_spec (existsParent v hv)
  let H : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (u ∈ C ∨ parent u = v) ∧ (v ∈ C ∨ parent v = u)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  have old := hc.reach H (fun _ hu _ hv h => ⟨h, .inl hu, .inl hv⟩)
  have conn : H.Connected := by
    apply (connected_iff_exists_forall_reachable (G := H)).mpr
    refine ⟨r, fun v => ?_⟩
    by_cases hv : v ∈ C
    · exact old v hv
    · obtain ⟨hp, hpv⟩ := spec v hv
      have edge : H.Adj (parent v) v := ⟨hpv, .inl hp, .inr rfl⟩
      exact (old _ hp).trans edge.reachable
  obtain ⟨F, hFH, hF⟩ := conn.exists_isTree_le
  have hFG : F ≤ G := fun _ _ h => (hFH h).1
  let T := G.toSubgraph F hFG
  have span := toSubgraph.isSpanning F hFG
  refine ⟨T, span, (T.spanningCoeEquivCoeOfSpanning span).isTree_iff.mp hF, ?_⟩
  intro v hv
  have hvC := (mem_sdiff.mp hv).2
  have : Nontrivial V := ⟨⟨r, v, fun he => hvC (he ▸ hc.root_mem)⟩⟩
  classical
  obtain ⟨u, hu⟩ := hF.connected.preconnected.exists_adj_of_nontrivial v
  have unique (w : V) (hw : F.Adj v w) : parent v = w := (hFH hw).2.1.resolve_left hvC
  have hd : F.degree v = 1 := degree_eq_one_iff_existsUnique_adj.mpr
    ⟨u, hu, fun w hw => (unique w hw).symm.trans (unique u hu)⟩
  simpa [leaves, T] using hd

/-- Final attachment (Lemma 3), expressed using the boundary of the expanded core. -/
theorem finish (hc : Core G r C) (hdom : ∀ v, v ∈ covered G (covered G C)) :
    ∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧
      (covered G C).card - C.card ≤ (leaves T).card := by
  let B := covered G C
  let Z := univ \ B
  have existsParent (v : V) (hv : v ∉ B) := (mem_covered.mp (hdom v)).resolve_left hv
  let parent (v : V) := if hv : v ∈ B then r else Classical.choose (existsParent v hv)
  have spec (v : V) (hv : v ∉ B) : parent v ∈ B ∧ G.Adj (parent v) v := by
    simpa only [parent, dite_eq_right hv] using Classical.choose_spec (existsParent v hv)
  let D := C ∪ Z.image parent
  have hCD : C ⊆ D := subset_union_left
  have hDB : D ⊆ B := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact subset_covered _ h
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      exact (spec w (mem_sdiff.mp hw).2).1
  have dom (v : V) : v ∈ covered G D := by
    by_cases hv : v ∈ B
    · exact covered_mono hCD hv
    · have hp : parent v ∈ D := mem_union_right _ (mem_image_of_mem parent
          (mem_sdiff.mpr ⟨mem_univ v, hv⟩))
      exact mem_covered.mpr (.inr ⟨_, hp, (spec v hv).2⟩)
  obtain ⟨T, hspan, htree, hleaf⟩ := tree_of_dominating_core (hc.enlarge hCD hDB) dom
  refine ⟨T, hspan, htree, ?_⟩
  have hsize : D.card ≤ C.card + Z.card := (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  have hz : Z.card = Fintype.card V - B.card := by simp [Z, card_sdiff_of_subset (subset_univ _)]
  have hT := card_le_card hleaf
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hT
  have hB := card_le_card (subset_univ B)
  rw [card_univ] at hB
  change B.card - C.card ≤ _
  omega

end ManyLeaves
