module

public import ManyLeaves.Algorithm

@[expose] public section
open SimpleGraph Finset
namespace ManyLeaves

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The paper's Y, including leaves whose expansion found no new children. -/
def PartialTree.leafSet (T : PartialTree V) : Finset V :=
  T.seen.filter fun v => (outputGraph T.edges).degree v = 1

private theorem add_old_degree (T : PartialTree V) (S : Finset V) (p : V → V)
    {v : V} (hv : v ∉ S) (hp : ∀ w ∈ S, p w ≠ v) :
    (outputGraph (T.add S p).edges).degree v = (outputGraph T.edges).degree v := by
  change ((outputGraph _).neighborFinset v).card = ((outputGraph _).neighborFinset v).card
  apply congrArg Finset.card
  ext w
  rw [(outputGraph _).mem_neighborFinset, (outputGraph _).mem_neighborFinset]
  simp only [outputGraph, PartialTree.add, mem_union, mem_image, Prod.mk.injEq]
  grind

omit [DecidableRel G.Adj] in
/-- Each new vertex is adjacent only to its chosen parent. -/
private theorem add_new_degree {r : V} {T : PartialTree V} (hT : T.Valid G r)
    (S : Finset V) (p : V → V) (hf : Disjoint T.seen S)
    (hp : ∀ w ∈ S, p w ∈ T.seen) {v : V} (hv : v ∈ S) :
    (outputGraph (T.add S p).edges).degree v = 1 := by
  have hnv := fun (w : V) (hw : w ∈ S) => fun (he : p w = v) =>
    disjoint_left.mp hf (he ▸ hp w hw) hv
  have old₁ (w : V) (h : (v,w) ∈ T.edges) := disjoint_left.mp hf (hT.edge _ h).1 hv
  have old₂ (w : V) (h : (w,v) ∈ T.edges) := disjoint_left.mp hf (hT.edge _ h).2.1 hv
  apply degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨p v, ?_, ?_⟩
  · exact ⟨Ne.symm (hnv v hv), .inr (mem_union_right _ (mem_image_of_mem _ hv))⟩
  · intro w h
    simp only [outputGraph, PartialTree.add, mem_union, mem_image, Prod.mk.injEq] at h
    grind

omit [DecidableRel G.Adj] in
/-- Lemma 3. Simultaneously attaching fresh vertices does not decrease the number of actual leaves. -/
theorem PartialTree.leaves_le_add {r : V} {T : PartialTree V} (hT : T.Valid G r)
    (S : Finset V) (p : V → V) (hf : Disjoint T.seen S)
    (hp : ∀ w ∈ S, p w ∈ T.seen) :
    T.leafSet.card ≤ (T.add S p).leafSet.card := by
  let kept := T.leafSet \ S.image p
  have hk : kept ⊆ T.seen := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).1
  have hsub : kept ∪ S ⊆ (T.add S p).leafSet := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨hL,hn⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨mem_union_left _ (hk h),
        (add_old_degree T S p (fun hs => disjoint_left.mp hf (hk h) hs)
          (fun w hw he => hn (mem_image.mpr ⟨w,hw,he⟩))).trans (mem_filter.mp hL).2⟩
    · exact mem_filter.mpr ⟨mem_union_right _ h, add_new_degree hT S p hf hp h⟩
  have ha := card_le_card hsub
  rw [card_union_of_disjoint (hf.mono_left hk)] at ha
  have hb := Finset.card_le_card_sdiff_add_card (s := T.leafSet) (t := S.image p)
  have hc : (S.image p).card ≤ S.card := card_image_le
  dsimp [kept] at ha
  omega


private theorem boundary_subset_leaves {r : V} {S : SearchState V} (h : History G r S) :
    covered G S.core \ S.core ⊆ (replay G r S.order).leafSet := by
  obtain ⟨valid, seen, tail⟩ := h.replay_spec
  intro v hv
  obtain ⟨hvB,hvC⟩ := mem_sdiff.mp hv
  have hvT := seen.symm ▸ hvB
  obtain ⟨u,hu,huniq⟩ := valid.child v (fun he => hvC (he ▸ h.core.root_mem)) hvT
  refine mem_filter.mpr ⟨hvT, degree_eq_one_iff_existsUnique_adj.mpr ⟨u, ?_, ?_⟩⟩
  · exact ⟨(valid.edge _ hu).2.2.ne.symm, .inr hu⟩
  · intro w hw
    exact huniq w (hw.2.resolve_left (fun he => hvC (tail _ he)))

/-- Attempted expansions which left the vertex a leaf. Such vertices stay leaves
through all later search stages, since all their neighbors have been seen. -/
private def expandedLeaves (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (S : SearchState V) :=
  S.core ∩ (replay G r S.order).leafSet

private theorem expandedLeaves_expand {r v : V} {S : SearchState V} (h : History G r S) :
    expandedLeaves G r S ⊆ expandedLeaves G r (S.expand v) := by
  intro x hx
  obtain ⟨hcore,hL⟩ := mem_inter.mp hx
  obtain ⟨hxT,hdeg⟩ := mem_filter.mp hL
  have seen := h.replay_spec.2.1
  refine mem_inter.mpr ⟨mem_insert_of_mem hcore, mem_filter.mpr ⟨mem_union_left _ hxT, ?_⟩⟩
  apply Eq.trans (add_old_degree _ _ _ (fun hm => (mem_sdiff.mp hm).2 hxT) ?_) hdeg
  intro w hw he
  have adj := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1
  exact (mem_sdiff.mp hw).2 (seen.symm ▸ mem_covered.mpr (.inr ⟨x,hcore,he ▸ adj⟩))

private theorem expandedLeaves_move {r : V} {S : SearchState V} {a b : ℕ} {zero : Bool} {m : Move V}
    (h : History G r S) (legal : m.Legal G S.core a b zero) :
    expandedLeaves G r S ⊆ expandedLeaves G r (m.apply S) := by
  cases m with
  | e2 l => exact expandedLeaves_expand h
  | e1 l w => exact (expandedLeaves_expand h).trans (expandedLeaves_expand (h.expand legal.1))
  | e3 l u w =>
    have h₁ := h.expand legal.2.1
    have h₂ := h₁.expand (v := u) (mem_covered.mpr (.inr ⟨l, mem_insert_self .., legal.2.2.1⟩))
    exact ((expandedLeaves_expand h).trans (expandedLeaves_expand h₁)).trans (expandedLeaves_expand h₂)

private theorem expandedLeaves_runStage {vs : List V} (hv : ∀ v, v ∈ vs) (d i fuel : ℕ) {r : V} {S : SearchState V}
    (h : History G r S) : expandedLeaves G r S ⊆ expandedLeaves G r (runStage G vs d i fuel S).state := by
  induction fuel generalizing S with
  | zero => exact Subset.rfl
  | succ fuel ih =>
    simp only [runStage, findMoveWithParents_fst hv]
    split
    · exact Subset.rfl
    · rename_i m hm
      have legal := findMoveCosted_legal hm
      exact (expandedLeaves_move h legal).trans (ih (m.history h legal))

private theorem leaf_partition {r : V} {S : SearchState V} (h : History G r S) :
    (replay G r S.order).leafSet.card =
      ((covered G S.core).card - S.core.card) + (expandedLeaves G r S).card := by
  have partition : (replay G r S.order).leafSet =
      (covered G S.core \ S.core) ∪ expandedLeaves G r S := by
    ext v
    constructor
    · intro hv
      by_cases hc : v ∈ S.core
      · exact mem_union_right _ (mem_inter.mpr ⟨hc,hv⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h.replay_spec.2.1 ▸ (mem_filter.mp hv).1,hc⟩)
    · intro hv
      exact (mem_union.mp hv).elim (fun hb => boundary_subset_leaves h hb) (fun hs => (mem_inter.mp hs).2)
  rw [partition, card_union_of_disjoint, card_sdiff_of_subset (subset_covered _)]
  exact disjoint_left.mpr fun _ hb hs => (mem_sdiff.mp hb).2 (mem_inter.mp hs).1

/-- The executable partial tree at the end of stage i. -/
def stageTree (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (d : ℕ) (r : V) (i : ℕ) :=
  replay G r (runStages G vs d r i).state.order

/-- The paper's X, the seen vertices whose degree in the partial tree differs from one. -/
def PartialTree.nonleaves (T : PartialTree V) := T.seen \ T.leafSet

/-- Lemma 3 for the actual final attachment procedure. -/
theorem completeTree_preserves_leaves {vs : List V} (hv : ∀ v, v ∈ vs) {r : V}
    {T : PartialTree V} (hT : T.Valid G r) (dom : ∀ v, v ∈ covered G T.seen) :
    T.leafSet.card ≤ (completeTree G vs r T).leafSet.card :=
  PartialTree.leaves_le_add hT _ _ disjoint_sdiff (fun w hw => (finalParent_spec hv r dom w hw).1)


/-- Lemma 3 for the executable attachment with saved stage-zero parents. -/
theorem attachFromWitnesses_preserves_leaves {vs : List V} (hv : ∀ v, v ∈ vs)
    {r : V} {T : PartialTree V} (valid : T.Valid G r) {B : Finset V}
    (hsub : B ⊆ T.seen) (dom : ∀ w, w ∈ covered G B) :
    T.leafSet.card ≤ (attachFromWitnesses T (witnessEdges G vs B)).1.leafSet.card := by
  rw [attachFromWitnesses_eq hv T r hsub dom]
  apply PartialTree.leaves_le_add valid _ _ disjoint_sdiff
  intro w hw
  apply hsub
  exact (finalParent_spec hv r dom w
    (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hw).2 (hsub h)⟩)).1

private theorem stage_counts {r : V} {S : SearchState V} (h : History G r S) :
    let T := replay G r S.order
    T.nonleaves.card + (expandedLeaves G r S).card = S.core.card ∧
    T.nonleaves.card + T.leafSet.card = (covered G S.core).card := by
  let T := replay G r S.order
  have sub : T.leafSet ⊆ T.seen := filter_subset _ _
  have split := card_sdiff_add_card_eq_card sub
  have seen := h.replay_spec.2.1
  change T.seen = _ at seen
  have count := leaf_partition h
  change T.leafSet.card = _ at count
  have incl := card_le_card (subset_covered (G := G) S.core)
  change T.nonleaves.card + (expandedLeaves G r S).card = S.core.card ∧
    T.nonleaves.card + T.leafSet.card = (covered G S.core).card
  unfold PartialTree.nonleaves
  rw [seen] at split ⊢
  omega

/-- Observation 2 for every recorded expansion history. -/
theorem History.neighbor_outside_is_leaf {r : V} {S : SearchState V} (hh : History G r S)
    {v w : V} (hv : v ∈ (replay G r S.order).seen) (hw : w ∉ (replay G r S.order).seen)
    (hadj : G.Adj v w) : v ∈ (replay G r S.order).leafSet := by
  rw [hh.replay_spec.2.1] at hv hw
  exact boundary_subset_leaves hh (mem_sdiff.mpr ⟨hv, fun hc =>
    hw (mem_covered.mpr (.inr ⟨v,hc,hadj⟩))⟩)

section
variable {vs : List V} (hv : ∀ v, v ∈ vs) (hlen : vs.length = Fintype.card V)
    {d : ℕ} (hd : 7 ≤ d) (hmin : ∀ v, d ≤ G.degree v) (r : V)

include hv hlen hd hmin in
/-- Lemma 5 at stage zero, with x and y counted by partial-tree degree. -/
theorem stage_zero_leaf_growth :
    let T := stageTree G vs d r 0
    (d - 2) * T.nonleaves.card ≤ 3 * T.leafSet.card := by
  obtain ⟨hh,hs,_⟩ := runStages_spec hv hlen hd hmin r 0
  have he := hs.efficient
  let S := (runStages G vs d r 0).state
  change (d+1)*S.core.card + 3*(covered G {r}).card ≤
    (d+1)*({r} : Finset V).card + 3*(covered G S.core).card at he
  rw [card_singleton, Nat.mul_one] at he
  have hi : G.neighborFinset r ⊆ covered G {r} := fun w hw =>
    mem_covered.mpr (.inr ⟨r,mem_singleton_self _,(G.mem_neighborFinset _ _).mp hw⟩)
  have hdeg := (hmin r).trans (card_le_card hi)
  let T := stageTree G vs d r 0
  obtain ⟨hX,hB⟩ := stage_counts hh
  change T.nonleaves.card + _ = S.core.card at hX
  change T.nonleaves.card + T.leafSet.card = (covered G S.core).card at hB
  have hsize : T.nonleaves.card ≤ S.core.card := by omega
  have hm := Nat.mul_le_mul_left (d+1) hsize
  rw [← hB, Nat.mul_add] at he
  have eq : d+1 = (d-2)+3 := by omega
  have balance : (d-2)*T.nonleaves.card + 3*T.nonleaves.card ≤ (d+1)*S.core.card := by
    simpa only [← Nat.add_mul, ← eq] using hm
  change (d-2)*T.nonleaves.card ≤ 3*T.leafSet.card
  omega

include hv hlen hd hmin in
/-- Lemma 5 at subsequent stages, with the denominator cleared. -/
theorem stage_leaf_growth (i : ℕ) :
    let T := stageTree G vs d r i
    let U := stageTree G vs d r (i+1)
    let a := outsideCap d (i+1)
    a * U.nonleaves.card + 2 * T.leafSet.card ≤
      a * T.nonleaves.card + 2 * U.leafSet.card := by
  let S := (runStages G vs d r i).state
  let D := (runStages G vs d r (i+1)).state
  let T := stageTree G vs d r i
  let U := stageTree G vs d r (i+1)
  let a := outsideCap d (i+1)
  have hh := (runStages_spec hv hlen hd hmin r i).1
  obtain ⟨hh',_,hs,_⟩ := runStages_spec hv hlen hd hmin r (i+1)
  have he := (hs i le_rfl).efficient
  change (a+2)*D.core.card + 2*(covered G S.core).card ≤
    (a+2)*S.core.card + 2*(covered G D.core).card at he
  have hspent : expandedLeaves G r S ⊆ expandedLeaves G r D := expandedLeaves_runStage hv d (i+1) _ hh
  have hm := Nat.mul_le_mul_left (a+2) (card_le_card hspent)
  obtain ⟨hX,hB⟩ := stage_counts hh
  obtain ⟨hX',hB'⟩ := stage_counts hh'
  change T.nonleaves.card + _ = S.core.card at hX
  change U.nonleaves.card + _ = D.core.card at hX'
  change T.nonleaves.card + T.leafSet.card = (covered G S.core).card at hB
  change U.nonleaves.card + U.leafSet.card = (covered G D.core).card at hB'
  rw [← hX, ← hX', ← hB, ← hB'] at he
  dsimp only [S,D] at he hm
  simp only [Nat.mul_add, Nat.add_mul] at he hm
  change a * U.nonleaves.card + 2*T.leafSet.card ≤ a * T.nonleaves.card + 2*U.leafSet.card
  omega

include hv hlen hd hmin in
private theorem stage_end (hG : G.Connected) (i : ℕ) :
    let C := (runStages G vs d r i).state.core
    (∀ v, v ∈ covered G (covered G C)) ∧ Exhausted G C (outsideCap d i) (beta d i) (i == 0) := by
  induction i with
  | zero =>
    have hs := (runStages_spec hv hlen hd hmin r 0).2.1
    exact ⟨stage_zero_covers_twice hs.core hs.exhausted hG, hs.exhausted⟩
  | succ i ih =>
    have hs := (runStages_spec hv hlen hd hmin r (i+1)).2.2.1 i le_rfl
    exact ⟨fun v => covered_mono (covered_mono hs.grows) (ih.1 v), hs.exhausted⟩

include hv hlen hd hmin in
/-- The tree actually returned by the algorithm retains at least the leaf count
of its last partial tree (the output guarantee of Lemma 3). -/
theorem constructManyLeavesTree_leaf_gain (default : V) (hG : G.Connected) :
    let out := constructManyLeavesTree G vs default d
    (stageTree G vs d out.root (lastStage d)).leafSet.card ≤
      (univ.filter fun v => (outputGraph out.edges).degree v = 1).card := by
  let r := (maxDegreeRoot G vs default).1
  let st := runStages G vs d r (lastStage d)
  let B := covered G (runStages G vs d r 0).state.core
  have hh := (runStages_spec hv hlen hd hmin r (lastStage d)).1
  obtain ⟨valid,seen,_⟩ := hh.replay_spec
  obtain ⟨cache,sub⟩ := runStages_parents hv hlen hd hmin r (lastStage d)
  have dom := (stage_end hv hlen hd hmin r hG 0).1
  have gain := attachFromWitnesses_preserves_leaves hv valid (seen.symm ▸ sub) dom
  change (replay G r st.state.order).leafSet.card ≤ (univ.filter fun v =>
      (outputGraph (attachFromWitnesses (replayCosted G vs.length r st.state.order).1
        st.parents).1.edges).degree v = 1).card
  rw [replayCosted_fst]
  change st.parents = witnessEdges G vs B at cache
  rw [cache]
  exact gain

include hv hlen hd hmin in
/-- Lemma 4 on the executable tree, with leaf membership determined by degree one. -/
theorem stage_neighbors (hG : G.Connected) (i : ℕ) :
    let T := stageTree G vs d r i
    (∀ v ∈ T.leafSet, (G.neighborFinset v \ T.seen).card ≤ beta d i) ∧
    ∀ w ∉ T.seen, (∃ v ∈ T.leafSet, G.Adj v w) ∧
      (G.neighborFinset w \ T.seen).card ≤ outsideCap d i ∧
      d - outsideCap d i ≤ (T.leafSet.bipartiteAbove G.Adj w).card := by
  have hh := (runStages_spec hv hlen hd hmin r i).1
  obtain ⟨dom,hs⟩ := stage_end hv hlen hd hmin r hG i
  have seen := hh.replay_spec.2.1
  dsimp only [stageTree]
  rw [seen]
  refine ⟨fun v hv => hs.e2 _ (seen ▸ (mem_filter.mp hv).1), ?_⟩
  intro w hw
  obtain ⟨v,hv,hadj⟩ := (mem_covered.mp (dom w)).resolve_left hw
  have leaf := hh.neighbor_outside_is_leaf (seen.symm ▸ hv) (seen.symm ▸ hw) hadj
  refine ⟨⟨v,leaf,hadj⟩,hs.e1 v hv w hw hadj,(outside_boundary_neighbors hmin dom hs hw).trans ?_⟩
  exact card_le_card (filter_subset_filter _ (boundary_subset_leaves hh))

include hv hlen hd hmin in
/-- Lemma 6, with y equal to the number of degree-one vertices. -/
theorem stage_outside_le (hG : G.Connected) (i : ℕ) :
    let T := stageTree G vs d r i
    ((Fintype.card V - T.seen.card : ℕ) : ℚ) ≤ c d i * T.leafSet.card := by
  have hh := (runStages_spec hv hlen hd hmin r i).1
  obtain ⟨dom,hs⟩ := stage_end hv hlen hd hmin r hG i
  have h := boundary_count hmin dom hs
  have hl := card_le_card (boundary_subset_leaves hh)
  rw [card_sdiff_of_subset (subset_covered _)] at hl
  have hz := h.trans (Nat.mul_le_mul_left _ hl)
  dsimp only [stageTree]
  rw [hh.replay_spec.2.1]
  unfold c
  rw [div_mul_eq_mul_div, le_div_iff₀]
  · rw [mul_comm]
    exact_mod_cast hz
  · exact_mod_cast (show 0 < d - outsideCap d i by unfold outsideCap aDelta; omega)

end
end ManyLeaves
