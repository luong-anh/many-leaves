module

public import ManyLeaves.External.Simarova.SelectiveExpansion

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (touching mem_touching mem_fresh)

namespace ManyLeaves.Literature.Simarova

open PartialCover

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev reserved (C A : Finset V) := A.biUnion (fresh G C)

private abbrev residual (S B : Finset V) := (univ : Finset V) \ (S ∪ B)

private theorem mem_residual {S B : Finset V} {v : V} :
    v ∈ residual S B ↔ v ∉ S ∧ v ∉ B := by
  simp [residual, not_or]

private theorem residual_antitone {S B T B' : Finset V} (h : S ∪ B ⊆ T ∪ B') :
    residual T B' ⊆ residual S B := by
  intro v hv
  exact mem_sdiff.mpr ⟨mem_univ _, fun hs => (mem_sdiff.mp hv).2 (h hs)⟩

private theorem original_contacts_disjoint {C D : Finset V}
    (hone : ∀ r ∈ covered G C, (G.neighborFinset r ∩ D).card ≤ 1) :
    (D : Set V).PairwiseDisjoint (touching G C) := by
  intro x hx y hy hxy
  change Disjoint (touching G C x) (touching G C y)
  rw [Finset.disjoint_left]
  intro r hrx hry
  obtain ⟨hrx, hr⟩ := (mem_touching G).mp hrx
  have hry := ((mem_touching G).mp hry).1
  have hsub : {x, y} ⊆ G.neighborFinset r ∩ D := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hrx.symm, hx⟩,
      mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hry.symm, hy⟩⟩
  have hcard := card_le_card hsub
  rw [card_pair hxy] at hcard
  have := hone r hr
  omega

private theorem reserve_no_residual {C A : Finset V} {S : PartialCover G}
    (hS : covered G C ⊆ S.vertices) {a : V} (ha : a ∈ A) :
    Disjoint (G.neighborFinset a) (residual S.vertices (reserved G C A)) := by
  rw [Finset.disjoint_left]
  intro x hx hd
  obtain ⟨hxS, hxB⟩ := mem_residual.mp hd
  exact hxB (mem_biUnion.mpr ⟨a, ha, mem_sdiff.mpr ⟨hx, fun h => hxS (hS h)⟩⟩)

private structure RepairState (C A₀ : Finset V) where
  tree : PartialCover G
  roots : Finset V
  roots_subset : roots ⊆ A₀
  core_subset : C ⊆ tree.core
  vertices_subset : covered G C ⊆ tree.vertices
  roots_unexpanded : Disjoint tree.core roots
  reserved_outside : Disjoint tree.vertices (reserved G C roots)
  expanded_covered : covered G tree.core ⊆ tree.vertices ∪ reserved G C roots
  residual_subset : residual tree.vertices (reserved G C roots) ⊆
    residual (covered G C) (reserved G C A₀)
  balance_bound : credit G C ≤ balance G tree roots (reserved G C roots)

private theorem residual_covered {S B X : Finset V} {r : V}
    (h : G.neighborFinset r ∩ residual S B ⊆ X) :
    G.neighborFinset r ⊆ (S ∪ B) ∪ X := by
  intro x hx
  by_cases hs : x ∈ S ∪ B
  · exact mem_union_left _ hs
  · exact mem_union_right _ (h (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ _, hs⟩⟩))

/-- The original contacts of newly attached residual vertices pay for the repairs.
The only contact that can be expanded in the repair is its first center. -/
private theorem repair {C A₀ : Finset V} (S : RepairState G C A₀)
    (hroots : A₀ ⊆ covered G C)
    (hone : ∀ r ∈ covered G C,
      (G.neighborFinset r ∩ residual (covered G C) (reserved G C A₀)).card ≤ 1)
    (hthree : ∀ x ∈ residual (covered G C) (reserved G C A₀), 3 ≤ (touching G C x).card)
    {T : PartialCover G} {A' P X K : Finset V} {r : V}
    (hA : A' ⊆ S.roots) (hrA' : r ∉ A')
    (hB : reserved G C S.roots = P ∪ reserved G C A')
    (hPB : Disjoint P (reserved G C A'))
    (hX : X ⊆ residual S.tree.vertices (reserved G C S.roots))
    (hK : K ⊆ P ∪ X)
    (hV : T.vertices = S.tree.vertices ∪ P ∪ X)
    (hcore : T.core = insert r S.tree.core ∪ K)
    (hr : r ∈ S.roots ∨
      (G.neighborFinset r ∩ residual S.tree.vertices (reserved G C S.roots)).Nonempty)
    (hnew : ∀ v ∈ insert r K,
      G.neighborFinset v ∩ residual S.tree.vertices (reserved G C S.roots) ⊆ X)
    (hXpos : X.Nonempty)
    (hpay : 8 * (K.card + 1) + (if r ∈ S.roots then 0 else 1) ≤
      3 * P.card + 6 * X.card) :
    ∃ T' : RepairState G C A₀, T'.tree.vertices = T.vertices ∧
      S.tree.vertices.card < T'.tree.vertices.card := by
  let B := reserved G C S.roots
  let B' := reserved G C A'
  let D := residual S.tree.vertices B
  change B = P ∪ B' at hB
  have hP : P ⊆ B := by rw [hB]; exact subset_union_left
  have hBsub : B' ⊆ B := by rw [hB]; exact subset_union_right
  have hSP : Disjoint S.tree.vertices P := S.reserved_outside.mono_right hP
  have hXP : Disjoint (S.tree.vertices ∪ P) X := by
    rw [Finset.disjoint_left]
    intro x hx hxx
    obtain ⟨hs,hb⟩ := mem_residual.mp (hX hxx)
    exact (mem_union.mp hx).elim hs (fun hp => hb (hP hp))
  have hXB : Disjoint X B := by
    rw [Finset.disjoint_left]
    exact fun _ hx hb => (mem_residual.mp (hX hx)).2 hb
  have hSX : Disjoint S.tree.vertices X :=
    hXP.mono_left subset_union_left
  have hST : S.tree.vertices ⊆ T.vertices := by
    rw [hV]
    exact subset_union_left.trans subset_union_left
  have hsub : S.tree.vertices ∪ B ⊆ T.vertices ∪ B' := by
    rw [hV,hB]
    intro v hv
    simp only [mem_union] at hv ⊢
    tauto
  have hsubX : (S.tree.vertices ∪ B) ∪ X ⊆ T.vertices ∪ B' := by
    refine union_subset hsub ?_
    rw [hV]
    exact subset_union_right.trans subset_union_left
  have hCsub : S.tree.core ⊆ T.core := by
    rw [hcore]
    exact (subset_insert _ _).trans subset_union_left
  have hKS : Disjoint S.tree.vertices K :=
    (disjoint_union_right.mpr ⟨hSP,hSX⟩).mono_right hK
  have hrK : ∀ v ∈ insert r K, G.neighborFinset v ⊆ T.vertices ∪ B' := by
    intro v hv
    exact (residual_covered G (hnew v hv)).trans hsubX
  have hclos : covered G T.core ⊆ T.vertices ∪ B' := by
    intro v hv
    rcases (mem_covered G).mp hv with hv | ⟨w,hw,hwv⟩
    · exact mem_union_left _ (T.core_subset hv)
    · by_cases h : w ∈ S.tree.core
      · exact hsub (S.expanded_covered ((mem_covered G).mpr (.inr ⟨w,h,hwv⟩)))
      · have hw' : w ∈ insert r K := by
          rw [hcore] at hw
          simp only [mem_union,mem_insert] at hw ⊢
          tauto
        exact hrK w hw' ((G.mem_neighborFinset ..).mpr hwv)
  have hkeep : Disjoint (creditedLeaves G S.tree S.roots B) T.core := by
    rw [Finset.disjoint_left]
    intro w hw hwT
    obtain ⟨hwS,hwC,hwA,hwn⟩ := (mem_creditedLeaves G).mp hw
    rw [hcore,mem_union,mem_insert] at hwT
    rcases hwT with (rfl | hwT) | hwT
    · rcases hr with hr | ⟨x,hx⟩
      · exact hwA hr
      · exact (mem_sdiff.mp (mem_inter.mp hx).2).2 (hwn (mem_inter.mp hx).1)
    · exact hwC hwT
    · exact Finset.disjoint_left.mp hKS hwS hwT
  let W := X.biUnion (touching G C)
  let F := W.erase r
  have hWold : W ⊆ covered G C := by
    intro v hv
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hv
    exact ((mem_touching G).mp hx).2
  have hWdata {v : V} (hv : v ∈ W) :
      ∃ x ∈ X, G.Adj v x ∧ x ∈ D := by
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
    exact ⟨x,hx,((mem_touching G).mp hv).1.symm,hX hx⟩
  have hWA : Disjoint W S.roots := by
    rw [Finset.disjoint_left]
    intro v hv hvA
    obtain ⟨x,_,ha,hd⟩ := hWdata hv
    exact Finset.disjoint_left.mp (reserve_no_residual G S.vertices_subset hvA)
      ((G.mem_neighborFinset ..).mpr ha) hd
  have hFW : F ⊆ W := erase_subset _ _
  have hF : F ⊆ creditedLeaves G T A' B' := by
    intro v hv
    obtain ⟨hvr,hvW⟩ := mem_erase.mp hv
    obtain ⟨x,hx,hvx,hxD⟩ := hWdata hvW
    have hvOld := hWold hvW
    have hvS := S.vertices_subset hvOld
    refine (mem_creditedLeaves G).mpr ⟨hST hvS, ?_,
      fun hvA => Finset.disjoint_left.mp hWA hvW (hA hvA), ?_⟩
    · intro hvT
      rw [hcore,mem_union,mem_insert] at hvT
      rcases hvT with (h | h) | h
      · exact hvr h
      · exact (mem_sdiff.mp hxD).2 (S.expanded_covered
          ((mem_covered G).mpr (.inr ⟨v,h,hvx⟩)))
      · exact Finset.disjoint_left.mp hKS hvS h
    · apply (residual_covered G _).trans hsubX
      intro y hy
      obtain ⟨hyN,hyD⟩ := mem_inter.mp hy
      have hTwo : {x,y} ⊆ G.neighborFinset v ∩ residual (covered G C) (reserved G C A₀) := by
        rw [insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvx,S.residual_subset hxD⟩,
          mem_inter.mpr ⟨hyN,S.residual_subset hyD⟩⟩
      have heq : x = y := by
        by_contra hne
        have hc := (card_le_card hTwo).trans (hone v hvOld)
        rw [card_pair hne] at hc
        omega
      exact heq ▸ hx
  have hFold : Disjoint (creditedLeaves G S.tree S.roots B) F := by
    rw [Finset.disjoint_left]
    intro v hv hvF
    obtain ⟨x,_,hvx,hd⟩ := hWdata (hFW hvF)
    exact (mem_sdiff.mp hd).2 (((mem_creditedLeaves G).mp hv).2.2.2
      ((G.mem_neighborFinset ..).mpr hvx))
  have hWcard : 3 * X.card ≤ W.card := by
    have hp := (original_contacts_disjoint G hone).subset (show
        (X : Set V) ⊆ residual (covered G C) (reserved G C A₀) from hX.trans S.residual_subset)
    rw [card_biUnion hp, Nat.mul_comm, ← sum_const_nat (by intros; rfl : ∀ x ∈ X, (3 : ℕ) = 3)]
    exact sum_le_sum fun x hx => hthree x (S.residual_subset (hX hx))
  have hFcard : 3 * X.card ≤ F.card + (if r ∈ S.roots then 0 else 1) := by
    by_cases hr : r ∈ S.roots
    · have hrW : r ∉ W := fun h => Finset.disjoint_left.mp hWA h hr
      simpa only [ite_eq_left hr, F, erase_eq_of_notMem hrW, Nat.add_zero] using hWcard
    · have hErase := pred_card_le_card_erase (s := W) (a := r)
      simp only [ite_eq_right hr]
      change 3 * X.card ≤ (W.erase r).card + 1
      omega
  have hVc : T.vertices.card = S.tree.vertices.card + (P.card + X.card) := by
    rw [hV,card_union_of_disjoint hXP,card_union_of_disjoint hSP,Nat.add_assoc]
  have hCc : T.core.card ≤ S.tree.core.card + (K.card + 1) := by
    rw [hcore]
    have h := card_union_le (insert r S.tree.core) K
    have h' := card_insert_le (s := S.tree.core) (a := r)
    omega
  have hb := balance_gain G (creditedLeaves_mono G hST hA hsub hkeep)
    hF hFold hVc.ge hCc
  have hbalance : credit G C ≤ balance G T A' B' := by
    have hbase := S.balance_bound
    change credit G C ≤ balance G S.tree S.roots B at hbase
    omega
  have hDA : Disjoint T.core A' := by
    rw [Finset.disjoint_left]
    intro v hv hvA
    rw [hcore,mem_union, mem_insert] at hv
    rcases hv with (rfl | hv) | hv
    · exact hrA' hvA
    · exact Finset.disjoint_left.mp S.roots_unexpanded hv (hA hvA)
    · exact Finset.disjoint_left.mp hKS (S.vertices_subset (hroots (S.roots_subset (hA hvA)))) hv
  have hDB : Disjoint T.vertices B' := by
    rw [hV]
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨S.reserved_outside.mono_right hBsub,hPB⟩,hXB.mono_right hBsub⟩
  exact ⟨⟨T,A',hA.trans S.roots_subset,S.core_subset.trans hCsub,
    S.vertices_subset.trans hST,hDA,hDB,hclos,
    (residual_antitone hsub).trans S.residual_subset,hbalance⟩,rfl,
    by
      change S.tree.vertices.card < T.vertices.card
      have := card_pos.mpr hXpos
      omega⟩

private abbrev outsideNeighbors (D : Finset V) (v : V) := G.neighborFinset v ∩ D

private theorem drop_pair {C A : Finset V} {r : V} (hr : r ∈ A)
    (hdisj : (A : Set V).PairwiseDisjoint (fresh G C)) :
    reserved G C A = fresh G C r ∪ reserved G C (A.erase r) ∧
      Disjoint (fresh G C r) (reserved G C (A.erase r)) := by
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← insert_erase hr]
    exact biUnion_insert
  · rw [disjoint_biUnion_right]
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact hdisj hr ha (Ne.symm hne)

private theorem attach_old {C A₀ : Finset V} (S : RepairState G C A₀)
    (hroots : A₀ ⊆ covered G C)
    (hone : ∀ r ∈ covered G C,
      (outsideNeighbors G (residual (covered G C) (reserved G C A₀)) r).card ≤ 1)
    (hthree : ∀ x ∈ residual (covered G C) (reserved G C A₀), 3 ≤ (touching G C x).card)
    {r : V} (hr : r ∈ S.tree.vertices)
    (hrtwo : 2 ≤ (outsideNeighbors G (residual S.tree.vertices (reserved G C S.roots)) r).card) :
    ∃ T : RepairState G C A₀, S.tree.vertices.card < T.tree.vertices.card := by
  let X := outsideNeighbors G (residual S.tree.vertices (reserved G C S.roots)) r
  change 2 ≤ X.card at hrtwo
  have hp : X.Nonempty := card_pos.mp (by omega)
  have hrA : r ∉ S.roots := by
    intro hrA
    obtain ⟨v,hv⟩ := hp
    exact Finset.disjoint_left.mp (reserve_no_residual G S.vertices_subset hrA)
      (mem_inter.mp hv).1 (mem_inter.mp hv).2
  let T := attach G S.tree r X hr inter_subset_left
  obtain ⟨S',_,hS'⟩ := repair G S hroots hone hthree (T := T) (A' := S.roots)
    (r := r) (P := ∅) (K := ∅) (X := X) Subset.rfl hrA
    (empty_union _).symm (disjoint_empty_left _) inter_subset_right (empty_subset _)
    (by simp [T,PartialCover.attach]) (by simp [T,PartialCover.attach]) (.inr hp)
    (by simp [X]) hp (by simp [hrA]; omega)
  exact ⟨S',hS'⟩

private theorem attach_from_pair {C A₀ : Finset V} (S : RepairState G C A₀)
    (hroots : A₀ ⊆ covered G C) (hsize : ∀ r ∈ A₀, (fresh G C r).card = 2)
    (hdisj : (A₀ : Set V).PairwiseDisjoint (fresh G C))
    (hone : ∀ r ∈ covered G C,
      (outsideNeighbors G (residual (covered G C) (reserved G C A₀)) r).card ≤ 1)
    (hthree : ∀ x ∈ residual (covered G C) (reserved G C A₀), 3 ≤ (touching G C x).card)
    {b : V} (hb : b ∈ reserved G C S.roots)
    (hbtwo : 2 ≤ (outsideNeighbors G (residual S.tree.vertices (reserved G C S.roots)) b).card) :
    ∃ T : RepairState G C A₀, S.tree.vertices.card < T.tree.vertices.card := by
  obtain ⟨a,ha,hba⟩ := mem_biUnion.mp hb
  have haS := S.vertices_subset (hroots (S.roots_subset ha))
  let P := fresh G C a
  let X := outsideNeighbors G (residual S.tree.vertices (reserved G C S.roots)) b
  change 2 ≤ X.card at hbtwo
  have hp : X.Nonempty := card_pos.mp (by omega)
  let T₁ := attach G S.tree a P haS sdiff_subset
  let T := attach G T₁ b X (mem_union_right _ hba) inter_subset_left
  obtain ⟨hB,hP⟩ := drop_pair G ha (hdisj.subset S.roots_subset)
  obtain ⟨S',_,hS'⟩ := repair G S hroots hone hthree (T := T) (A' := S.roots.erase a)
    (r := a) (P := P) (K := {b}) (X := X) (erase_subset _ _) (notMem_erase _ _)
    hB hP inter_subset_right (singleton_subset_iff.mpr (mem_union_left _ hba))
    rfl (by ext v; simp [T,T₁,PartialCover.attach]; tauto) (.inl ha)
    (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact (disjoint_iff_inter_eq_empty.mp
          (reserve_no_residual G S.vertices_subset ha)).symm ▸ empty_subset _
      · obtain rfl := mem_singleton.mp hv
        exact Subset.rfl)
    hp (by
      have hPcard := hsize a (S.roots_subset ha)
      change P.card = 2 at hPcard
      change 2 ≤ X.card at hbtwo
      simp [ha,hPcard]
      omega)
  exact ⟨S',hS'⟩

private theorem attach_via_pair {C A₀ : Finset V} (S : RepairState G C A₀)
    (hroots : A₀ ⊆ covered G C) (hsize : ∀ r ∈ A₀, (fresh G C r).card = 2)
    (hdisj : (A₀ : Set V).PairwiseDisjoint (fresh G C))
    (hone : ∀ r ∈ covered G C,
      (outsideNeighbors G (residual (covered G C) (reserved G C A₀)) r).card ≤ 1)
    (hthree : ∀ x ∈ residual (covered G C) (reserved G C A₀), 3 ≤ (touching G C x).card)
    {b x : V} (hb : b ∈ reserved G C S.roots)
    (hx : x ∈ residual S.tree.vertices (reserved G C S.roots)) (hbx : G.Adj b x)
    (hbOne : (outsideNeighbors G (residual S.tree.vertices (reserved G C S.roots)) b).card ≤ 1)
    (hxtwo : 2 ≤ (outsideNeighbors G (residual S.tree.vertices (reserved G C S.roots)) x).card) :
    ∃ T : RepairState G C A₀, S.tree.vertices.card < T.tree.vertices.card := by
  obtain ⟨a,ha,hba⟩ := mem_biUnion.mp hb
  have haS := S.vertices_subset (hroots (S.roots_subset ha))
  let P := fresh G C a
  let D := residual S.tree.vertices (reserved G C S.roots)
  let U := outsideNeighbors G D x
  let X := insert x U
  have hxU : x ∉ U := fun h => G.notMem_neighborFinset_self x (mem_inter.mp h).1
  have hp : X.Nonempty := ⟨x,mem_insert_self _ _⟩
  have hX : X ⊆ D := insert_subset_iff.mpr ⟨hx,inter_subset_right⟩
  have hNb : outsideNeighbors G D b = {x} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hbx,hx⟩)) (by simpa using hbOne)).symm
  let T₁ := attach G S.tree a P haS sdiff_subset
  let T₂ := attach G T₁ b {x} (mem_union_right _ hba)
    (singleton_subset_iff.mpr ((G.mem_neighborFinset ..).mpr hbx))
  let T := attach G T₂ x U (mem_union_right _ (mem_singleton_self _)) inter_subset_left
  obtain ⟨hB,hP⟩ := drop_pair G ha (hdisj.subset S.roots_subset)
  have hbne : b ≠ x := fun h => (mem_residual.mp hx).2 (h ▸ hb)
  obtain ⟨S',_,hS'⟩ := repair G S hroots hone hthree (T := T) (A' := S.roots.erase a)
    (r := a) (P := P) (K := {b,x}) (X := X) (erase_subset _ _) (notMem_erase _ _)
    hB hP hX (insert_subset_iff.mpr ⟨mem_union_left _ hba,
      singleton_subset_iff.mpr (mem_union_right _ (mem_insert_self _ _))⟩)
    (by ext v; simp [T,T₁,T₂,PartialCover.attach,X])
    (by ext v; simp [T,T₁,T₂,PartialCover.attach]; tauto) (.inl ha)
    (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact (disjoint_iff_inter_eq_empty.mp
          (reserve_no_residual G S.vertices_subset ha)).symm ▸ empty_subset _
      · rcases mem_insert.mp hv with hvb | hv
        · rw [hvb]
          change outsideNeighbors G D b ⊆ X
          rw [hNb]
          exact singleton_subset_iff.mpr (mem_insert_self _ _)
        · obtain rfl := mem_singleton.mp hv
          exact subset_insert _ _)
    hp (by
      have hPcard := hsize a (S.roots_subset ha)
      change P.card = 2 at hPcard
      change 2 ≤ U.card at hxtwo
      have hXcard : X.card = U.card + 1 := card_insert_of_notMem hxU
      simp [ha,hPcard,hXcard,card_pair hbne]
      omega)
  exact ⟨S',hS'⟩

private theorem attach_residual_star {C A₀ : Finset V} (S : RepairState G C A₀)
    (hroots : A₀ ⊆ covered G C)
    (hone : ∀ r ∈ covered G C,
      (outsideNeighbors G (residual (covered G C) (reserved G C A₀)) r).card ≤ 1)
    (hthree : ∀ x ∈ residual (covered G C) (reserved G C A₀), 3 ≤ (touching G C x).card)
    {x : V} (hx : x ∈ residual S.tree.vertices (reserved G C S.roots))
    (hxtwo : 2 ≤ (outsideNeighbors G (residual S.tree.vertices (reserved G C S.roots)) x).card) :
    ∃ T : RepairState G C A₀, S.tree.vertices.card < T.tree.vertices.card := by
  let D := residual S.tree.vertices (reserved G C S.roots)
  let U := outsideNeighbors G D x
  let X := insert x U
  have hxU : x ∉ U := fun h => G.notMem_neighborFinset_self x (mem_inter.mp h).1
  have hp : X.Nonempty := ⟨x,mem_insert_self _ _⟩
  have hX : X ⊆ D := insert_subset_iff.mpr ⟨hx,inter_subset_right⟩
  have hcnt := hthree x (S.residual_subset hx)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (touching G C x).card by omega)
  obtain ⟨hxr,hrC⟩ := (mem_touching G).mp hr
  have hrS := S.vertices_subset hrC
  have hNr : x ∈ outsideNeighbors G D r := mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hxr.symm,hx⟩
  have hNr' : outsideNeighbors G D r = {x} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hNr) (by
      have hle := card_le_card (inter_subset_inter Subset.rfl S.residual_subset :
        outsideNeighbors G D r ⊆ outsideNeighbors G (residual (covered G C) (reserved G C A₀)) r)
      simpa using hle.trans (hone r hrC))).symm
  have hrA : r ∉ S.roots := fun hrA =>
    Finset.disjoint_left.mp (reserve_no_residual G S.vertices_subset hrA)
      (mem_inter.mp hNr).1 hx
  let T₁ := attach G S.tree r {x} hrS (singleton_subset_iff.mpr (mem_inter.mp hNr).1)
  let T := attach G T₁ x U (mem_union_right _ (mem_singleton_self _)) inter_subset_left
  obtain ⟨S',_,hS'⟩ := repair G S hroots hone hthree (T := T) (A' := S.roots)
    (r := r) (P := ∅) (K := {x}) (X := X) Subset.rfl hrA
    (empty_union _).symm (disjoint_empty_left _) hX
    (singleton_subset_iff.mpr (mem_union_right _ (mem_insert_self _ _)))
    (by ext v; simp [T,T₁,PartialCover.attach,X])
    (by ext v; simp [T,T₁,PartialCover.attach]; tauto) (.inr ⟨x,hNr⟩)
    (by
      intro v hv
      rcases mem_insert.mp hv with hvr | hv
      · rw [hvr]
        change outsideNeighbors G D r ⊆ X
        rw [hNr']
        exact singleton_subset_iff.mpr (mem_insert_self _ _)
      · obtain rfl := mem_singleton.mp hv
        exact subset_insert _ _)
    hp (by
      change 2 ≤ U.card at hxtwo
      have hXcard : X.card = U.card + 1 := card_insert_of_notMem hxU
      simp [hrA,hXcard]
      omega)
  exact ⟨S',hS'⟩

/-- Simarova, Sections 4.1–4.2. Starting with the reserved pairs, the local
attachments preserve the advance-credit potential and give the residual
degree conditions for the global attachment. -/
theorem normalize_reserved {C A₀ : Finset V}
    (hC : (G.induce (C : Set V)).Connected)
    (hroots : A₀ ⊆ covered G C)
    (hsize : ∀ r ∈ A₀, (fresh G C r).card = 2)
    (hdisj : (A₀ : Set V).PairwiseDisjoint (fresh G C))
    (hone : ∀ r ∈ covered G C,
      (G.neighborFinset r ∩ (univ \ (covered G C ∪ A₀.biUnion (fresh G C)))).card ≤ 1)
    (hthree : ∀ x ∈ univ \ (covered G C ∪ A₀.biUnion (fresh G C)),
      3 ≤ (touching G C x).card) :
    ∃ (T : PartialCover G) (A : Finset V),
      let B := A.biUnion (fresh G C)
      let D := univ \ (T.vertices ∪ B)
      let E := D.filter fun e => ∃ b ∈ B, G.Adj e b
      let R := (D \ E).filter fun r => ∃ e ∈ E, G.Adj r e
      A ⊆ A₀ ∧ C ⊆ T.core ∧ covered G C ⊆ T.vertices ∧ Disjoint T.core A ∧
        Disjoint T.vertices B ∧ covered G T.core ⊆ T.vertices ∪ B ∧
        D ⊆ univ \ (covered G C ∪ A₀.biUnion (fresh G C)) ∧
        credit G C ≤ balance G T A B ∧
        (∀ r ∈ T.vertices, (G.neighborFinset r ∩ D).card ≤ 1) ∧
        (∀ b ∈ B, (G.neighborFinset b ∩ D).card ≤ 1) ∧
        (∀ e ∈ E, (G.neighborFinset e ∩ D).card ≤ 1) ∧
        (∀ r ∈ R, (G.neighborFinset r ∩ D).card ≤ 1) := by
  classical
  have hinitRoots : Disjoint C A₀ := by
    rw [Finset.disjoint_left]
    intro r hr hrA
    have := fresh_card_zero G hr
    have := hsize r hrA
    omega
  have hinitChildren : Disjoint (covered G C) (reserved G C A₀) := by
    rw [disjoint_biUnion_right]
    exact fun _ _ => disjoint_sdiff_self_right
  let S₀ : RepairState G C A₀ :=
    ⟨ofCore G C hC, A₀, Subset.rfl, Subset.rfl, Subset.rfl,
      hinitRoots,hinitChildren,subset_union_left,Subset.rfl,
      credit_le_balance_ofCore G hC (fun r hr => by rw [hsize r hr]; decide)⟩
  let good (S : RepairState G C A₀) : Prop :=
    let B := reserved G C S.roots
    let D := residual S.tree.vertices B
    let E := D.filter fun e => ∃ b ∈ B, G.Adj e b
    let R := (D \ E).filter fun r => ∃ e ∈ E, G.Adj r e
    (∀ r ∈ S.tree.vertices, (outsideNeighbors G D r).card ≤ 1) ∧
    (∀ b ∈ B, (outsideNeighbors G D b).card ≤ 1) ∧
    (∀ e ∈ E, (outsideNeighbors G D e).card ≤ 1) ∧
    (∀ r ∈ R, (outsideNeighbors G D r).card ≤ 1)
  have finish (S : RepairState G C A₀) : ∃ T, good T := by
    induction S using
      (measure fun S : RepairState G C A₀ => Fintype.card V - S.tree.vertices.card).wf.induction with
    | h S ih =>
      let B := reserved G C S.roots
      let D := residual S.tree.vertices B
      let E := D.filter fun e => ∃ b ∈ B, G.Adj e b
      let R := (D \ E).filter fun r => ∃ e ∈ E, G.Adj r e
      have grow (h : ∃ T : RepairState G C A₀, S.tree.vertices.card < T.tree.vertices.card) :
          ∃ T, good T := by
        obtain ⟨T,hT⟩ := h
        exact ih T (by
          change Fintype.card V - T.tree.vertices.card < Fintype.card V - S.tree.vertices.card
          have := card_le_univ T.tree.vertices
          omega)
      by_cases hS : ∀ r ∈ S.tree.vertices, (outsideNeighbors G D r).card ≤ 1
      swap
      · push Not at hS
        obtain ⟨r,hr,hr₂⟩ := hS
        exact grow (attach_old G S hroots hone hthree hr (Nat.succ_le_of_lt hr₂))
      by_cases hB : ∀ b ∈ B, (outsideNeighbors G D b).card ≤ 1
      swap
      · push Not at hB
        obtain ⟨b,hb,hb₂⟩ := hB
        exact grow (attach_from_pair G S hroots hsize hdisj hone hthree hb (Nat.succ_le_of_lt hb₂))
      by_cases hE : ∀ e ∈ E, (outsideNeighbors G D e).card ≤ 1
      swap
      · push Not at hE
        obtain ⟨e,he,he₂⟩ := hE
        obtain ⟨heD,b,hb,heb⟩ := mem_filter.mp he
        exact grow (attach_via_pair G S hroots hsize hdisj hone hthree hb heD heb.symm
          (hB b hb) (Nat.succ_le_of_lt he₂))
      by_cases hR : ∀ r ∈ R, (outsideNeighbors G D r).card ≤ 1
      · exact ⟨S,hS,hB,hE,hR⟩
      · push Not at hR
        obtain ⟨r,hr,hr₂⟩ := hR
        exact grow (attach_residual_star G S hroots hone hthree
          (mem_sdiff.mp (mem_filter.mp hr).1).1 (Nat.succ_le_of_lt hr₂))
  obtain ⟨T,hT⟩ := finish S₀
  exact ⟨T.tree,T.roots,T.roots_subset,T.core_subset,T.vertices_subset,T.roots_unexpanded,
    T.reserved_outside,T.expanded_covered,T.residual_subset,T.balance_bound,hT⟩

end ManyLeaves.Literature.Simarova
