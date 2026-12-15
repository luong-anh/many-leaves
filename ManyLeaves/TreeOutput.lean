module

public import ManyLeaves.Search

@[expose] public section
open SimpleGraph Finset
namespace ManyLeaves

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each pair represents an edge from a parent to a child. -/
def outputGraph (E : Finset (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u,v) ∈ E ∨ (v,u) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (E : Finset (V × V)) : DecidableRel (outputGraph E).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

structure PartialTree (V : Type*) where
  seen : Finset V
  edges : Finset (V × V)

structure PartialTree.Valid (G : SimpleGraph V) (r : V) (T : PartialTree V) : Prop where
  root : r ∈ T.seen
  edge : ∀ e ∈ T.edges, e.1 ∈ T.seen ∧ e.2 ∈ T.seen ∧ G.Adj e.1 e.2
  reaches : ∀ v ∈ T.seen, (outputGraph T.edges).Reachable r v
  acyclic : (outputGraph T.edges).IsAcyclic
  child : ∀ v, v ≠ r → v ∈ T.seen → ∃! u, (u,v) ∈ T.edges

def PartialTree.add (T : PartialTree V) (S : Finset V) (parent : V → V) : PartialTree V :=
  ⟨T.seen ∪ S, T.edges ∪ S.image (fun v => (parent v,v))⟩

omit [Fintype V] in
private theorem graph_insert (E : Finset (V × V)) (u v : V) :
    outputGraph (insert (u,v) E) = outputGraph E ⊔ SimpleGraph.edge u v := by
  ext a b
  simp only [outputGraph, mem_insert, Prod.mk.injEq, sup_adj, edge_adj]
  grind

omit [Fintype V] [DecidableRel G.Adj] in
private theorem add_one_valid {r v u : V} {T : PartialTree V} (h : T.Valid G r)
    (hv : v ∉ T.seen) (hu : u ∈ T.seen) (ha : G.Adj u v) :
    (⟨insert v T.seen, insert (u,v) T.edges⟩ : PartialTree V).Valid G r := by
  have old : ∀ a b, (outputGraph T.edges).Adj a b → a ∈ T.seen ∧ b ∈ T.seen := by
    intro a b hab
    rcases hab.2 with he | he
    · exact ⟨(h.edge _ he).1, (h.edge _ he).2.1⟩
    · exact ⟨(h.edge _ he).2.1, (h.edge _ he).1⟩
  refine ⟨mem_insert_of_mem h.root, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact ⟨mem_insert_of_mem hu, mem_insert_self .., ha⟩
    · obtain ⟨h₁,h₂,h₃⟩ := h.edge e he
      exact ⟨mem_insert_of_mem h₁, mem_insert_of_mem h₂, h₃⟩
  · intro w hw
    rw [graph_insert]
    have go (x) (hx : x ∈ T.seen) : (outputGraph T.edges ⊔ SimpleGraph.edge u v).Reachable r x := (h.reaches x hx).mono le_sup_left
    rcases mem_insert.mp hw with rfl | hw
    · have hedge : (outputGraph T.edges ⊔ SimpleGraph.edge u w).Adj u w :=
        Or.inr ((adj_edge u w).mpr ⟨rfl, ha.ne⟩)
      exact (go u hu).trans hedge.reachable
    · exact go w hw
  · rw [graph_insert]
    apply h.acyclic.sup_edge_of_not_reachable
    apply not_reachable_of_neighborSet_right_eq_empty ha.ne
    exact Set.eq_empty_iff_forall_notMem.mpr fun w hw => hv (old _ _ hw).1
  · intro w hwr hw
    rcases mem_insert.mp hw with rfl | hw
    · refine ⟨u, mem_insert_self .., fun a he => ?_⟩
      rcases mem_insert.mp he with he | he
      · exact congrArg Prod.fst he
      · exact (hv (h.edge _ he).2.1).elim
    · obtain ⟨p,hp,huniq⟩ := h.child w hwr hw
      refine ⟨p, mem_insert_of_mem hp, fun a he => ?_⟩
      rcases mem_insert.mp he with he | he
      · exact (hv ((show w = v from congrArg Prod.snd he) ▸ hw)).elim
      · exact huniq _ he

omit [Fintype V] [DecidableRel G.Adj] in
theorem PartialTree.Valid.add_valid {r : V} {T : PartialTree V} (h : T.Valid G r)
    {S : Finset V} {parent : V → V} (hf : Disjoint T.seen S)
    (hp : ∀ v ∈ S, parent v ∈ T.seen ∧ G.Adj (parent v) v) :
    (T.add S parent).Valid G r := by
  induction S using Finset.induction_on with
  | empty => simpa [PartialTree.add] using h
  | @insert v S hv ih =>
    have hsub : S ⊆ insert v S := subset_insert _ _
    have ih' := ih (hf.mono_right hsub) (fun v hv => hp v (hsub hv))
    have hv' : v ∉ (T.add S parent).seen := by
      have hn : v ∉ T.seen := fun h => disjoint_left.mp hf h (mem_insert_self ..)
      simp [PartialTree.add, hv, hn]
    have hpar := hp v (mem_insert_self ..)
    have ha := add_one_valid ih' hv' (mem_union_left _ hpar.1) hpar.2
    simpa [PartialTree.add, image_insert, union_insert] using ha

def PartialTree.expand (G : SimpleGraph V) [DecidableRel G.Adj] (T : PartialTree V) (u : V) :=
  T.add (G.neighborFinset u \ T.seen) (fun _ => u)

def replay (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : List V → PartialTree V
  | [] => ⟨{r}, ∅⟩
  | v :: rest => (replay G r rest).expand G v

/-- Replay the expansion history while charging `n` neighborhood queries per expansion. -/
def replayCosted (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (r : V) :
    List V → PartialTree V × ℕ
  | [] => (⟨{r}, ∅⟩, 0)
  | v :: rest =>
    let res := replayCosted G n r rest
    (res.1.expand G v, res.2 + n)

theorem replayCosted_fst (n : ℕ) (r : V) (order : List V) :
    (replayCosted G n r order).1 = replay G r order := by
  induction order with
  | nil => rfl
  | cons v rest ih => simp [replayCosted, replay, ih]

theorem replayCosted_snd (n : ℕ) (r : V) (order : List V) :
    (replayCosted G n r order).2 = order.length * n := by
  induction order with
  | nil => simp [replayCosted]
  | cons v rest ih =>
    simp only [replayCosted, List.length_cons, ih, Nat.add_mul, Nat.one_mul]

private theorem seen_expand {T : PartialTree V} {C : Finset V} {v : V}
    (hT : T.seen = covered G C) (hv : v ∈ T.seen) :
    (T.expand G v).seen = covered G (insert v C) := by
  ext w
  simp only [PartialTree.expand, PartialTree.add, mem_union, mem_sdiff, hT, mem_covered,
    mem_insert, G.mem_neighborFinset]
  constructor
  · intro h
    rcases h with h | ⟨h,_⟩
    · simpa only [mem_insert] using mem_covered.mp (covered_mono (subset_insert v C) (mem_covered.mpr h))
    · exact .inr ⟨v, Or.inl rfl, h⟩
  · intro h
    rcases h with (rfl | h) | ⟨u, (rfl | hu), huw⟩
    · exact Or.inl (mem_covered.mp (hT ▸ hv))
    · exact Or.inl (.inl h)
    · by_cases hw : w ∈ covered G C
      · exact Or.inl (mem_covered.mp hw)
      · exact Or.inr ⟨huw, fun ht => hw (mem_covered.mpr ht)⟩
    · exact Or.inl (.inr ⟨u,hu,huw⟩)

theorem History.replay_spec {r : V} {S : SearchState V} (h : History G r S) :
    let T := replay G r S.order
    T.Valid G r ∧ T.seen = covered G S.core ∧ ∀ e ∈ T.edges, e.1 ∈ S.core := by
  have init : (⟨{r}, ∅⟩ : PartialTree V).Valid G r := by
    refine ⟨by simp, by simp, ?_, ?_, by simp⟩
    · intro v hv
      have : v = r := by simpa using hv
      subst v
      exact .refl _
    · have : outputGraph (∅ : Finset (V × V)) = ⊥ := by ext; simp [outputGraph]
      rw [this]
      exact isAcyclic_bot
  induction h with
  | start =>
    change ((⟨{r}, ∅⟩ : PartialTree V).expand G r).Valid G r ∧ _ ∧ _
    refine ⟨init.add_valid disjoint_sdiff (fun v hv => ⟨mem_singleton_self _, (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1⟩), ?_, ?_⟩
    · ext v
      simp [replay, PartialTree.expand, PartialTree.add, mem_covered, G.mem_neighborFinset]
    · intro e he
      simp [replay, PartialTree.expand, PartialTree.add] at he
      obtain ⟨w, _, hEq⟩ := he
      simpa using congrArg Prod.fst hEq |>.symm
  | @expand S v _ hv ih =>
    obtain ⟨hT,hseen,htail⟩ := ih
    have hv' := hseen.symm ▸ hv
    refine ⟨hT.add_valid disjoint_sdiff (fun w hw => ⟨hv', (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1⟩),
      seen_expand hseen hv', ?_⟩
    intro e he
    rcases mem_union.mp he with he | he
    · exact mem_insert_of_mem (htail e he)
    · obtain ⟨w,_,rfl⟩ := mem_image.mp he
      exact mem_insert_self ..

/-- Attach each outside vertex to the first adjacent vertex of the partial tree. -/
def finalParent (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (r : V)
    (B : Finset V) (w : V) : V :=
  ((vs.find? fun u => decide (u ∈ B ∧ G.Adj u w))).getD r

/-- Costed parent search: charges one query for each vertex inspected in `vs`. -/
def findFinalParentCosted (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (B : Finset V) (w : V) : List V → V × ℕ
  | [] => (r, 0)
  | u :: us =>
    if decide (u ∈ B ∧ G.Adj u w) then (u, 1)
    else
      let rest := findFinalParentCosted G r B w us
      (rest.1, rest.2 + 1)

omit [Fintype V] in
theorem findFinalParentCosted_fst (r : V) (B : Finset V) (w : V) (vs : List V) :
    (findFinalParentCosted G r B w vs).1 = finalParent G vs r B w := by
  induction vs with
  | nil => simp [findFinalParentCosted, finalParent]
  | cons u us ih =>
    unfold findFinalParentCosted finalParent
    rw [List.find?_cons]
    cases h : decide (u ∈ B ∧ G.Adj u w)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp

omit [Fintype V] in
theorem findFinalParentCosted_snd_le (r : V) (B : Finset V) (w : V) (vs : List V) :
    (findFinalParentCosted G r B w vs).2 ≤ vs.length := by
  induction vs with
  | nil => simp [findFinalParentCosted]
  | cons u us ih =>
    unfold findFinalParentCosted
    split
    · simp
    · dsimp only
      simp only [List.length_cons]
      omega

def completeTree (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (r : V)
    (T : PartialTree V) : PartialTree V :=
  T.add (univ \ T.seen) (finalParent G vs r T.seen)

/-- Costed scan over `ws` attaching every vertex outside `B` to its first adjacent vertex in `B`. -/
def attachOutsideCosted (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (r : V)
    (B : Finset V) : List V → Finset (V × V) × ℕ
  | [] => (∅, 0)
  | w :: ws =>
    let rest := attachOutsideCosted G vs r B ws
    if w ∈ B then (rest.1, rest.2 + 1)
    else
      let p := findFinalParentCosted G r B w vs
      (insert (p.1, w) rest.1, rest.2 + 1 + p.2)

omit [Fintype V] in
private theorem mem_attachOutsideCosted (vs : List V) (r : V) (B : Finset V)
    (ws : List V) (e : V × V) :
    e ∈ (attachOutsideCosted G vs r B ws).1 ↔
      ∃ w ∈ ws, w ∉ B ∧ e = (finalParent G vs r B w, w) := by
  induction ws with
  | nil => simp [attachOutsideCosted]
  | cons w ws ih =>
    unfold attachOutsideCosted
    by_cases hw : w ∈ B
    · simp only [hw, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨x, hx, hxB, rfl⟩
        exact ⟨x, .inr hx, hxB, rfl⟩
      · rintro ⟨x, rfl | hx, hxB, rfl⟩
        · exact (hxB hw).elim
        · exact ⟨x, hx, hxB, rfl⟩
    · simp only [hw, ↓reduceIte, mem_insert, ih, List.mem_cons, findFinalParentCosted_fst]
      constructor
      · rintro (rfl | ⟨x, hx, hxB, rfl⟩)
        · exact ⟨w, .inl rfl, hw, rfl⟩
        · exact ⟨x, .inr hx, hxB, rfl⟩
      · rintro ⟨x, rfl | hx, hxB, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨x, hx, hxB, rfl⟩

omit [Fintype V] in
private theorem attachOutsideCosted_steps_le (vs : List V) (r : V) (B : Finset V)
    (ws : List V) :
    (attachOutsideCosted G vs r B ws).2 ≤ ws.length * (vs.length + 1) := by
  induction ws with
  | nil => simp [attachOutsideCosted]
  | cons w ws ih =>
    unfold attachOutsideCosted
    by_cases hw : w ∈ B
    · simp only [hw, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [hw, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hp := findFinalParentCosted_snd_le (G := G) r B w vs
      omega

def completeTreeCosted (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (r : V)
    (T : PartialTree V) : PartialTree V × ℕ :=
  let att := attachOutsideCosted G vs r T.seen vs
  (⟨univ, T.edges ∪ att.1⟩, att.2)

theorem completeTreeCosted_fst {vs : List V} (hv : ∀ v, v ∈ vs) (r : V) (T : PartialTree V) :
    (completeTreeCosted G vs r T).1 = completeTree G vs r T := by
  unfold completeTreeCosted completeTree PartialTree.add
  dsimp only
  congr 1
  · ext v; simp
  · congr 1
    ext e
    rw [mem_attachOutsideCosted, mem_image]
    constructor
    · rintro ⟨w, _, hwB, rfl⟩
      exact ⟨w, mem_sdiff.mpr ⟨mem_univ w, hwB⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hv w, (mem_sdiff.mp hw).2, rfl⟩

theorem completeTreeCosted_snd_le (vs : List V) (r : V) (T : PartialTree V) :
    (completeTreeCosted G vs r T).2 ≤ vs.length * (vs.length + 1) :=
  attachOutsideCosted_steps_le vs r T.seen vs

theorem finalParent_spec {vs : List V} (hv : ∀ v, v ∈ vs) (r : V) {B : Finset V}
    (dom : ∀ v, v ∈ covered G B) (w : V) (hw : w ∈ univ \ B) :
    finalParent G vs r B w ∈ B ∧ G.Adj (finalParent G vs r B w) w := by
  have hn := (mem_sdiff.mp hw).2
  obtain ⟨u,hu,ha⟩ := (mem_covered.mp (dom w)).resolve_left hn
  unfold finalParent
  cases hfind : vs.find? (fun u => decide (u ∈ B ∧ G.Adj u w)) with
  | some a =>
    simp only [Option.getD_some]
    exact of_decide_eq_true (List.find?_some (p := fun a : V => decide (a ∈ B ∧ G.Adj a w)) hfind)
  | none => exact ((List.find?_eq_none.mp hfind) u (hv u) (decide_eq_true ⟨hu,ha⟩)).elim

theorem attachParents_spec {r : V} {C : Finset V} {T : PartialTree V}
    (hT : T.Valid G r) (hseen : T.seen = covered G C)
    (htail : ∀ e ∈ T.edges, e.1 ∈ C) (hr : r ∈ C) (parent : V → V)
    (hp : ∀ w ∈ univ \ T.seen, parent w ∈ T.seen ∧ G.Adj (parent w) w) :
    let E := (T.add (univ \ T.seen) parent).edges
    ∃ hle : outputGraph E ≤ G, (outputGraph E).IsTree ∧
      boundarySize G C ≤ ((leaves (G.toSubgraph (outputGraph E) hle)).card : ℚ) := by
  let Z := univ \ T.seen
  let D := C ∪ Z.image parent
  let F := T.add Z parent
  have hF : F.Valid G r := hT.add_valid disjoint_sdiff hp
  have all : ∀ v, v ∈ F.seen := by
    intro v
    simp [F, Z, PartialTree.add]
  have hle : outputGraph F.edges ≤ G := by
    intro u v h
    rcases h.2 with he | he
    · exact (hF.edge _ he).2.2
    · exact (hF.edge _ he).2.2.symm
  refine ⟨hle, ⟨(connected_iff_exists_forall_reachable (G := outputGraph F.edges)).mpr
    ⟨r, fun w => hF.reaches w (all w)⟩, hF.acyclic⟩, ?_⟩
  have tailD (e) (he : e ∈ F.edges) : e.1 ∈ D := by
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ (htail e he)
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      exact mem_union_right _ (mem_image_of_mem _ hw)
  have hrD : r ∈ D := mem_union_left _ hr
  have sub : univ \ D ⊆ leaves (G.toSubgraph (outputGraph F.edges) hle) := by
    intro v hvD
    have hn := (mem_sdiff.mp hvD).2
    have hvr : v ≠ r := fun h => hn (h.symm ▸ hrD)
    obtain ⟨u,hu,huniq⟩ := hF.child v hvr (all v)
    have hdeg : (outputGraph F.edges).degree v = 1 := by
      apply degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨u, ⟨(hF.edge _ hu).2.2.ne.symm, .inr hu⟩, ?_⟩
      intro w hw
      exact huniq w (hw.2.resolve_left (fun ht => hn (tailD _ ht)))
    classical
    simpa [leaves] using hdeg
  have hcount := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hcount
  have hD : D.card ≤ C.card + Z.card := (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  have hB := card_le_card (subset_univ T.seen)
  rw [card_univ] at hB
  have hDC := card_le_card (subset_covered (G := G) C)
  have hZ : Z.card = Fintype.card V - T.seen.card := by simp [Z, card_sdiff_of_subset (subset_univ _)]
  have result : (covered G C).card - C.card ≤ (leaves (G.toSubgraph (outputGraph F.edges) hle)).card := by
    rw [hseen] at hB hZ
    omega
  unfold boundarySize
  have out := (Nat.cast_le (α := ℚ)).mpr result
  rwa [Nat.cast_sub hDC] at out

theorem completeTree_spec {vs : List V} (hv : ∀ v, v ∈ vs) {r : V} {C : Finset V}
    {T : PartialTree V} (hT : T.Valid G r) (hseen : T.seen = covered G C)
    (htail : ∀ e ∈ T.edges, e.1 ∈ C)
    (hr : r ∈ C) (dom : ∀ v, v ∈ covered G (covered G C)) :
    let E := (completeTree G vs r T).edges
    ∃ hle : outputGraph E ≤ G, (outputGraph E).IsTree ∧
      boundarySize G C ≤ ((leaves (G.toSubgraph (outputGraph E) hle)).card : ℚ) :=
  attachParents_spec hT hseen htail hr _ (finalParent_spec hv r (by rwa [hseen]))

/-- Scan the recorded witnesses once, retaining exactly the still-outside children. -/
def attachFromWitnesses (T : PartialTree V) (parents : Finset (V × V)) : PartialTree V × ℕ :=
  (⟨univ, T.edges ∪ parents.filter (fun e => e.2 ∉ T.seen)⟩, parents.card)

theorem attachFromWitnesses_eq {vs : List V} (hv : ∀ v, v ∈ vs) {B : Finset V} (T : PartialTree V) (r : V)
    (hsub : B ⊆ T.seen) (hdom : ∀ w, w ∈ covered G B) :
    (attachFromWitnesses T (witnessEdges G vs B)).1 =
      T.add (univ \ T.seen) (finalParent G vs r B) := by
  unfold attachFromWitnesses PartialTree.add
  dsimp only
  congr 1
  · ext v; simp
  · congr 1
    ext ⟨u,w⟩
    simp only [mem_filter, mem_witnessEdges hv, mem_image, mem_sdiff, mem_univ, true_and,
      Prod.mk.injEq, exists_eq_right_right]
    by_cases hw : w ∈ T.seen
    · simp [hw]
    · have hb : w ∉ B := fun h => hw (hsub h)
      obtain ⟨v,hvB,ha⟩ := (mem_covered.mp (hdom w)).resolve_left hb
      unfold finalParent
      cases h : vs.find? (fun a => decide (a ∈ B ∧ G.Adj a w)) with
      | some v => simp [hw,hb,eq_comm]
      | none => exact ((List.find?_eq_none.mp h) v (hv v) (decide_eq_true ⟨hvB,ha⟩)).elim

omit [Fintype V] in
theorem witnessEdges_card_le (vs : List V) (B : Finset V) : (witnessEdges G vs B).card ≤ vs.length := by
  unfold witnessEdges
  exact (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (List.length_filter_le ..))

end ManyLeaves
