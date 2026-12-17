module

public import ManyLeaves.External.GriggsWu.Boundary
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Girth

section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Contract each two-split of the old tree to an edge between its two children. -/
private def splitGraph (C : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ r ∈ covered G C, fresh G C r = {a,b}
  symm := ⟨fun _ _ ⟨hne,r,hr,hf⟩ => ⟨hne.symm,r,hr,hf.trans (pair_comm ..)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem split_outside {C : Finset V} {a b : V} (h : (splitGraph G C).Adj a b) :
    a ∉ covered G C := by
  obtain ⟨-,r,-,hf⟩ := h
  exact ((mem_fresh G).mp (by simp [hf] : a ∈ fresh G C r)).2

private theorem two_split_contacts {C : Finset V} {r v : V}
    (hd : ∀ w, 5 ≤ G.degree w) (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 2)
    (hn : ¬ Progress G C) (hr : r ∈ covered G C) (hrF : (fresh G C r).card = 2)
    (hv : v ∈ fresh G C r) :
    2 ≤ (touching G C v).card ∧
      ∀ s ∈ touching G C v, (fresh G C s).card = 2 := by
  have hvr := (mem_fresh G).mp hv
  have hrt := (mem_touching G).mpr ⟨hvr.1.symm,hr⟩
  have hpos := card_pos.mpr ⟨r,hrt⟩
  refine ⟨?_,?_⟩
  · by_contra! hc
    exact hn (two_split_unique_touch G hr hv (hs r hr) (by omega) (hd v))
  intro s hst
  obtain ⟨hvs,hsB⟩ := (mem_touching G).mp hst
  by_contra! hnot
  have hsmall := hs s hsB
  have hne : r ≠ s := fun h => hnot (h ▸ hrF)
  have hsing := fresh_singleton G hvs.symm hvr.2 (by omega : (fresh G C s).card ≤ 1)
  exact hn (two_split_kills G hr hsB hne hrF.ge (by simp [hsing])
    (by simpa [hsing] using hv))

private theorem split_unique {C : Finset V} {a b r s : V}
    (hn : ¬ Progress G C) (hr : r ∈ covered G C) (hs : s ∈ covered G C)
    (hab : a ≠ b) (hfr : fresh G C r = {a,b}) (hfs : fresh G C s = {a,b}) : r = s := by
  by_contra hne
  exact hn (two_split_kills G hr hs hne (by simp [hfr,hab]) (by simp [hfs])
    (by rw [hfr,hfs]))

private theorem splitGraph_two_neighbors {C : Finset V} {v w : V}
    (hd : ∀ u, 5 ≤ G.degree u) (hs : ∀ u ∈ covered G C, (fresh G C u).card ≤ 2)
    (hn : ¬ Progress G C) (ha : (splitGraph G C).Adj v w) :
    ∃ z ≠ w, (splitGraph G C).Adj v z := by
  obtain ⟨hvw,r,hr,hfr⟩ := ha
  have hv : v ∈ fresh G C r := by simp [hfr]
  obtain ⟨hct,hall⟩ := two_split_contacts G hd hs hn hr (by simp [hfr,hvw]) hv
  have hrv := (mem_touching G).mpr ⟨((mem_fresh G).mp hv).1.symm,hr⟩
  obtain ⟨s,hst⟩ := card_pos.mp (by rw [card_erase_of_mem hrv]; omega :
    0 < ((touching G C v).erase r).card)
  obtain ⟨hsr,hsT⟩ := mem_erase.mp hst
  have hsv := (mem_touching G).mp hsT
  have hsvF : v ∈ fresh G C s := (mem_fresh G).mpr ⟨hsv.1.symm,((mem_fresh G).mp hv).2⟩
  obtain ⟨z,hz⟩ := card_pos.mp (by rw [card_erase_of_mem hsvF,hall s hsT]; decide :
    0 < ((fresh G C s).erase v).card)
  have hzv := (mem_erase.mp hz).1
  have hsub : ({v,z} : Finset V) ⊆ fresh G C s :=
    insert_subset hsvF (singleton_subset_iff.mpr (mem_erase.mp hz).2)
  have hfs := (eq_of_subset_of_card_le hsub (by rw [hall s hsT]; simp [hzv.symm])).symm
  refine ⟨z,?_,hzv.symm,s,hsv.2,hfs⟩
  rintro rfl
  exact hsr (split_unique G hn hsv.2 hr hvw hfs hfr)

private theorem exists_split_cycle {C : Finset V} {v w : V}
    (hd : ∀ u, 5 ≤ G.degree u) (hs : ∀ u ∈ covered G C, (fresh G C u).card ≤ 2)
    (hn : ¬ Progress G C) (ha : (splitGraph G C).Adj v w) :
    ∃ n, 3 ≤ n ∧ n = (splitGraph G C).girth ∧ Nonempty ((cycleGraph n).Copy (splitGraph G C)) := by
  classical
  let H := splitGraph G C
  let A : Set V := {u | ∃ z, H.Adj u z}
  let K := H.induce A
  let : Fintype A := Fintype.ofFinite A
  have : Nonempty A := ⟨⟨v,w,ha⟩⟩
  have hdeg (u : A) : 2 ≤ K.degree u := by
    obtain ⟨z,hz⟩ := u.property
    obtain ⟨q,hqz,hq⟩ := splitGraph_two_neighbors G hd hs hn hz
    let a : A := ⟨z,u.val,hz.symm⟩
    let b : A := ⟨q,u.val,hq.symm⟩
    have hab : a ≠ b := fun h => hqz (congrArg Subtype.val h).symm
    have hsub : {a,b} ⊆ K.neighborFinset u :=
      insert_subset ((K.mem_neighborFinset ..).mpr hz)
        (singleton_subset_iff.mpr ((K.mem_neighborFinset ..).mpr hq))
    simpa [hab, K.card_neighborFinset_eq_degree] using card_le_card hsub
  have hsum := Finset.sum_le_sum (s := (univ : Finset A)) fun u (_ : u ∈ univ) => hdeg u
  rw [K.sum_degrees_eq_twice_card_edges] at hsum
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
  change Fintype.card A * 2 ≤ 2 * K.edgeFinset.card at hsum
  have hsize : Nat.card A ≤ K.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← K.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  obtain ⟨u,p,hp⟩ := K.exists_isCycle_of_card_le hsize
  have hH : ¬ H.IsAcyclic := by
    intro h
    exact h _ (hp.map (f := (SimpleGraph.Embedding.induce (G := H) A).toHom)
      (SimpleGraph.Embedding.induce (G := H) A).injective)
  obtain ⟨a,p,hp,hlen⟩ := H.exists_girth_eq_length.mpr hH
  have hthree := hp.three_le_length
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (by omega : 2 < p.length)).mpr ⟨a,p,hp,rfl⟩
  exact ⟨p.length,hthree,hlen.symm,⟨f⟩⟩

/-- Expand old leaves whose nonempty sets of children are pairwise disjoint. -/
private theorem disjoint_splits {C R : Finset V}
    (hR : R ⊆ covered G C) (hpos : ∀ r ∈ R, 0 < (fresh G C r).card)
    (hd : (R : Set V).PairwiseDisjoint (fresh G C)) :
    Expands G C (C ∪ R) ∧
      (C ∪ R).card = C.card + R.card ∧
      covered G (C ∪ R) = covered G C ∪ R.biUnion (fresh G C) := by
  induction R using Finset.induction_on with
  | empty => simp [Expands.refl]
  | @insert r R hr ih =>
    have hR' := (subset_insert r R).trans hR
    have hp' : ∀ v ∈ R, 0 < (fresh G C v).card := fun v hv => hpos v (mem_insert_of_mem hv)
    have hd' : (R : Set V).PairwiseDisjoint (fresh G C) :=
      fun _ hu _ hv hne => hd (mem_insert_of_mem hu) (mem_insert_of_mem hv) hne
    obtain ⟨hE,hcard,hco⟩ := ih hR' hp' hd'
    have hrB := hR (mem_insert_self ..)
    have hff : fresh G (C ∪ R) r = fresh G C r := by
      ext w
      simp only [mem_fresh, hco, mem_union, not_or]
      refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
      intro hm
      obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hm
      exact Finset.disjoint_left.mp
        (hd (mem_insert_self ..) (mem_insert_of_mem hv) (fun he => hr (he.symm ▸ hv)))
        ((mem_fresh G).mpr h) hw
    have hp : 0 < (fresh G (C ∪ R) r).card := hff ▸ hpos r (mem_insert_self ..)
    rw [union_insert]
    refine ⟨hE.step (hE.cover_subset hrB) hp, ?_, ?_⟩
    · rw [card_insert_expanded G hp,hcard,card_insert_of_notMem hr]
      omega
    · rw [covered_expand G (hE.cover_subset hrB),hff,hco,biUnion_insert]
      ac_rfl

def cycleSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem successor_val {n : ℕ} (i : Fin n) :
    (cycleSucc i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  change (i.val + 1) % n = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have he : i.val + 1 = n := by omega
    simp [he]

private theorem cycle_next {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i (cycleSucc i) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k + 2 := ⟨n-2,by omega⟩
  have he : cycleSucc i = i + 1 := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one]
    rfl
  rw [cycleGraph_adj,he]
  exact .inr (add_sub_cancel_left i 1)

structure SawCycle (C : Finset V) (n : ℕ) where
  length_le : 3 ≤ n
  child : Fin n ↪ V
  leaf : Fin n → V
  leaf_mem : ∀ i, leaf i ∈ covered G C
  split : ∀ i, fresh G C (leaf i) = {child i,child (cycleSucc i)}

namespace SawCycle

variable {G} {C : Finset V} {n : ℕ} (P : SawCycle G C n)

include P in
private theorem next_ne (i : Fin n) : cycleSucc i ≠ i := by
  intro he
  have h := congrArg Fin.val he
  have hn := P.length_le
  rw [successor_val] at h
  split at h <;> omega

include P in
private theorem next_next_ne (i : Fin n) : cycleSucc (cycleSucc i) ≠ i := by
  intro he
  have h := congrArg Fin.val he
  have hn := P.length_le
  rw [successor_val, successor_val] at h
  split at h <;> split at h <;> omega

private theorem child_out (i : Fin n) : P.child i ∉ covered G C :=
  ((mem_fresh G).mp (by rw [P.split]; exact mem_insert_self ..)).2

private theorem leaf_injective : Function.Injective P.leaf := by
  intro i j hij
  have he := (P.split i).symm.trans (hij.symm ▸ P.split j)
  have hi : P.child i ∈ ({P.child j,P.child (cycleSucc j)} : Finset V) :=
    he ▸ mem_insert_self ..
  have hj : P.child j ∈ ({P.child i,P.child (cycleSucc i)} : Finset V) :=
    he.symm ▸ mem_insert_self ..
  simp only [mem_insert, mem_singleton, P.child.injective.eq_iff] at hi hj
  rcases hi with he | hi
  · exact he
  rcases hj with he | hj
  · exact he.symm
  · exact (P.next_next_ne i (hj ▸ hi.symm)).elim

private noncomputable def ofCopy (hn : 3 ≤ n) (f : (cycleGraph n).Copy (splitGraph G C)) :
    SawCycle G C n := by
  classical
  have h (i : Fin n) := f.toHom.map_adj (cycle_next hn i)
  exact ⟨hn,⟨f,f.injective⟩,fun i => (h i).2.choose,fun i => (h i).2.choose_spec.1,
    fun i => (h i).2.choose_spec.2⟩

private theorem evenly_expand (m : ℕ) (hm : 2*m ≤ n) :
    ∃ D : Finset V, Expands G C D ∧ D.card = C.card + m ∧
      covered G D = covered G C ∪ univ.biUnion (fun i : Fin m =>
        ({P.child ⟨2*i.val,by omega⟩,P.child ⟨2*i.val+1,by omega⟩} : Finset V)) ∧
      ∀ w ∈ D, w ∈ C ∨ ∃ i : Fin m, w = P.leaf ⟨2*i.val,by omega⟩ := by
  let e (i : Fin m) : Fin n := ⟨2*i.val,by omega⟩
  let o (i : Fin m) : Fin n := ⟨2*i.val+1,by omega⟩
  have heo (i : Fin m) : cycleSucc (e i) = o i := by
    apply Fin.ext
    rw [successor_val]
    dsimp [e,o]
    rw [ite_eq_left (by omega)]
  let R : Finset V := univ.image (P.leaf ∘ e)
  have hR : R ⊆ covered G C := by
    intro w hw
    obtain ⟨i,-,rfl⟩ := mem_image.mp hw
    exact P.leaf_mem _
  have hs (i : Fin m) : fresh G C (P.leaf (e i)) = {P.child (e i),P.child (o i)} := by
    rw [P.split,heo]
  have hp (w : V) (hw : w ∈ R) : 0 < (fresh G C w).card := by
    obtain ⟨i,-,rfl⟩ := mem_image.mp hw
    simp [Function.comp_apply,hs]
  have hpair : (R : Set V).PairwiseDisjoint (fresh G C) := by
    intro x hx y hy hne
    obtain ⟨i,-,rfl⟩ := mem_image.mp hx
    obtain ⟨j,-,rfl⟩ := mem_image.mp hy
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    change Disjoint (fresh G C (P.leaf (e i))) (fresh G C (P.leaf (e j)))
    rw [hs,hs,Finset.disjoint_left]
    intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with he | he <;>
      have hv := congrArg Fin.val (P.child.injective he) <;> dsimp [e,o] at hv
    · exact hij (Fin.ext (by omega))
    · omega
    · omega
    · exact hij (Fin.ext (by omega))
  have hcard : R.card = m := by
    rw [card_image_of_injective _ ((P.leaf_injective).comp (fun _ _ h =>
      Fin.ext (by have he := congrArg Fin.val h; dsimp [e] at he; omega)))]
    simp
  obtain ⟨hE,hc,hcov⟩ := disjoint_splits G hR hp hpair
  refine ⟨C ∪ R,hE,by rw [hc,hcard],?_,?_⟩
  · rw [hcov]
    congr 1
    ext w
    rw [mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨v,hv,hw⟩
      obtain ⟨i,-,rfl⟩ := mem_image.mp hv
      exact ⟨i,mem_univ _,hs i ▸ hw⟩
    · rintro ⟨i,-,hi⟩
      exact ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,(hs i).symm ▸ hi⟩
  · intro w hw
    rcases mem_union.mp hw with hw | hw
    · exact .inl hw
    · obtain ⟨i,-,rfl⟩ := mem_image.mp hw
      exact .inr ⟨i,rfl⟩

private theorem prefix_expansion (m : ℕ) (hm : 2*m ≤ n) :
    ∃ D : Finset V, Expands G C D ∧ D.card = C.card + m ∧
      (∀ i : Fin n, P.child i ∈ covered G D ↔ i.val < 2*m) ∧
      (∀ w ∈ D, w ∈ C ∨ ∃ i : Fin m, w = P.leaf ⟨2*i.val,by omega⟩) := by
  obtain ⟨D,hE,hcard,hcov,hD⟩ := P.evenly_expand m hm
  refine ⟨D,hE,hcard,?_,hD⟩
  intro i
  rw [hcov]
  constructor
  · intro hi
    have hj := (mem_union.mp hi).resolve_left (P.child_out i)
    obtain ⟨j,-,hj⟩ := mem_biUnion.mp hj
    simp only [mem_insert,mem_singleton,P.child.injective.eq_iff,Fin.ext_iff] at hj
    omega
  intro hi
  apply mem_union_right
  let j : Fin m := ⟨i.val / 2,by omega⟩
  refine mem_biUnion.mpr ⟨j,mem_univ _,?_⟩
  simp only [mem_insert,mem_singleton,P.child.injective.eq_iff,Fin.ext_iff]
  dsimp [j]
  omega

private theorem cycle_cover_count {D : Finset V} (hE : Expands G C D) (k : ℕ) (hk : k ≤ n)
    (hcover : ∀ i : Fin n, i.val < k → P.child i ∈ covered G D) :
    (covered G C).card + k ≤ (covered G D).card := by
  let f (i : Fin k) : Fin n := i.castLE hk
  let A := univ.image (P.child ∘ f)
  have hsub : A ⊆ covered G D := by
    intro v hv
    obtain ⟨i,-,rfl⟩ := mem_image.mp hv
    exact hcover (f i) i.isLt
  have hdisj : Disjoint (covered G C) A := by
    rw [Finset.disjoint_left]
    intro v hv ha
    obtain ⟨i,-,rfl⟩ := mem_image.mp ha
    exact P.child_out (f i) hv
  have hA : A.card = k := by
    have hfin : Function.Injective f := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    rw [show A = _ from rfl,card_image_of_injective _ (P.child.injective.comp hfin)]
    simp
  simpa only [hA] using hE.new_cover_count hsub hdisj

include P in
/-- On an even saw cycle the alternating splits add twice as many
vertices as they expand, and kill the other half of the cycle's leaves. -/
private theorem even_progress (h : Even n) : Progress G C := by
  obtain ⟨m,hm⟩ := h
  have hsize := P.length_le
  obtain ⟨D,hE,hD,hcov,hcore⟩ := P.prefix_expansion m (by omega)
  have hB (i : Fin n) : P.child i ∈ covered G D := (hcov i).mpr (by omega)
  have hN := P.cycle_cover_count hE n le_rfl (fun i _ => hB i)
  let oddIndex (i : Fin m) : Fin n := ⟨2*i.val+1,by omega⟩
  let K : Finset V := univ.image (P.leaf ∘ oddIndex)
  have hK : K ⊆ dead G D := by
    intro w hw
    obtain ⟨i,-,rfl⟩ := mem_image.mp hw
    have hi := P.leaf_mem (oddIndex i)
    have hnot : P.leaf (oddIndex i) ∉ D := by
      intro hd
      rcases hcore _ hd with hd | ⟨j,hj⟩
      · have hzero := fresh_card_zero G hd
        simp only [P.split] at hzero
        have hpos : 0 < ({P.child (oddIndex i),P.child (cycleSucc (oddIndex i))} : Finset V).card :=
          card_pos.mpr ⟨_,mem_insert_self ..⟩
        omega
      · have he := congrArg Fin.val (P.leaf_injective hj)
        dsimp [oddIndex] at he
        omega
    apply dead_of_fresh_subset G hE.core_subset (hE.cover_subset hi) hnot
    rw [P.split]
    exact insert_subset (hB _) (singleton_subset_iff.mpr (hB _))
  have hdisj : Disjoint (dead G C) K := by
    rw [Finset.disjoint_left]
    intro w hw hk
    obtain ⟨i,-,rfl⟩ := mem_image.mp hk
    have hzero := (mem_dead G).mp hw |>.2.2
    rw [Function.comp_apply,P.split] at hzero
    exact (notMem_empty (P.child (oddIndex i))) (hzero ▸ mem_insert_self ..)
  have hKcard : K.card = m := by
    rw [card_image_of_injective _ (P.leaf_injective.comp fun _ _ h =>
      Fin.ext (by have he := congrArg Fin.val h; dsimp [oddIndex] at he; omega))]
    simp
  have hM := hE.dead_count hK hdisj
  rw [hKcard] at hM
  exact hE.progress (by omega) (by unfold credit; omega)

private def rotate (j : Fin n) : SawCycle G C n where
  length_le := P.length_le
  child := ⟨fun i => P.child (i+j),fun _ _ h => add_right_cancel (P.child.injective h)⟩
  leaf i := P.leaf (i+j)
  leaf_mem i := P.leaf_mem (i+j)
  split i := by
    have he (i : Fin n) : cycleSucc i = i + (⟨1,by have := P.length_le; omega⟩ : Fin n) :=
      Fin.ext (by rw [Fin.val_add]; rfl)
    have hcom : cycleSucc (i+j) = cycleSucc i + j := by simp only [he, add_right_comm]
    change fresh G C (P.leaf (i+j)) = {P.child (i+j),P.child (cycleSucc i + j)}
    rw [P.split,hcom]

private theorem split_adj (i : Fin n) :
    (splitGraph G C).Adj (P.child i) (P.child (cycleSucc i)) :=
  ⟨fun he => P.next_ne i (P.child.injective he).symm,P.leaf i,P.leaf_mem i,P.split i⟩

private def pathBack (z : Fin n) (hz : z.val = 0) :
    (i : Fin n) → (splitGraph G C).Walk (P.child i) (P.child z)
  | ⟨0,_⟩ => .copy .nil rfl (by congr 1; exact Fin.ext hz.symm)
  | ⟨k+1,hk⟩ =>
    let j : Fin n := ⟨k,by omega⟩
    have he : cycleSucc j = ⟨k+1,hk⟩ := Fin.ext (by simp [successor_val,j,hk])
    .cons (he ▸ (P.split_adj j).symm) (pathBack z hz j)
termination_by i => i.val

private theorem pathBack_spec (z : Fin n) (hz : z.val = 0) (i : Fin n) :
    (P.pathBack z hz i).IsPath ∧ (P.pathBack z hz i).length = i.val ∧
      ∀ j, P.child j ∈ (P.pathBack z hz i).support → j.val ≤ i.val := by
  cases i with
  | mk k hk =>
    induction k with
    | zero =>
      rw [pathBack]
      simp only [SimpleGraph.Walk.isPath_copy,SimpleGraph.Walk.IsPath.nil,
        SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_nil,SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_nil,List.mem_singleton,P.child.injective.eq_iff,true_and]
      exact fun j hj => by simp [hj]
    | succ k ih =>
      rw [pathBack]
      let j : Fin n := ⟨k,by omega⟩
      obtain ⟨hp,hlen,hs⟩ := ih j.isLt
      have hab : P.child ⟨k+1,hk⟩ ∉ (P.pathBack z hz j).support := by
        intro h
        have := hs ⟨k+1,hk⟩ h
        dsimp [j] at this
        omega
      refine ⟨hp.cons hab, by simp [hlen],?_⟩
      intro a ha
      simp only [SimpleGraph.Walk.support_cons,List.mem_cons,P.child.injective.eq_iff] at ha
      rcases ha with rfl | ha
      · exact le_rfl
      · exact (hs a ha).trans (Nat.le_succ _)

private theorem no_chord_from_zero (hg : (splitGraph G C).girth = n)
    (z i : Fin n) (hz : z.val = 0) (hi : 2 ≤ i.val) (hi' : i.val+1 < n) :
    ¬ (splitGraph G C).Adj (P.child z) (P.child i) := by
  intro ha
  obtain ⟨hp,hlen,-⟩ := P.pathBack_spec z hz i
  let p := P.pathBack z hz i
  let q := p.concat ha
  have hqLen : q.length = i.val + 1 := by rw [show q = _ from rfl,SimpleGraph.Walk.length_concat,hlen]
  have hq : q.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length]
    refine ⟨?_,by omega⟩
    simpa only [q,SimpleGraph.Walk.dropLast_concat,SimpleGraph.Walk.isPath_copy] using hp
  have hle := hq.girth_le_length
  omega

private theorem all_children_dead {D : Finset V} (hE : Expands G C D)
    (hcover : ∀ i, P.child i ∈ covered G D)
    (hbound : ∀ i, fresh G C (P.child i) ⊆ covered G D)
    (hcore : ∀ i, P.child i ∉ D) :
    (univ.map P.child) ⊆ dead G D := by
  intro v hv
  obtain ⟨i,-,rfl⟩ := mem_map.mp hv
  exact dead_of_fresh_subset G hE.core_subset (hcover i) (hcore i) (hbound i)

private theorem old_cycle_leaves {D : Finset V} (hE : Expands G C D)
    (hcover : ∀ i, P.child i ∈ covered G D) :
    let R := univ.image P.leaf
    R.card = n ∧ Disjoint (dead G C) R ∧ R \ D ⊆ dead G D := by
  dsimp only
  refine ⟨by rw [card_image_of_injective _ P.leaf_injective]; simp, ?_,?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hm
    obtain ⟨i,-,rfl⟩ := mem_image.mp hm
    have hzero := (mem_dead G).mp hv |>.2.2
    rw [P.split] at hzero
    exact (notMem_empty (P.child i)) (hzero ▸ mem_insert_self ..)
  · intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    obtain ⟨i,-,rfl⟩ := mem_image.mp hm
    apply dead_of_fresh_subset G hE.core_subset (hE.cover_subset (P.leaf_mem i)) hn
    rw [P.split]
    exact insert_subset (hcover _) (singleton_subset_iff.mpr (hcover _))

/-- The closed odd cycle case of Lemma 1. At length at least five, the
new leaves on the cycle pay for the extra split. -/
private theorem closed_odd_progress (m : ℕ) (hm : 2*m+1 = n) (hm2 : 2 ≤ m)
    (hclosed : ∀ i, fresh G C (P.child i) ⊆ univ.map P.child) : Progress G C := by
  obtain ⟨D,hE,hD,hcov,hcore⟩ := P.prefix_expansion m (by omega)
  let last : Fin n := ⟨2*m,by omega⟩
  have hlast : P.leaf last ∈ covered G D := hE.cover_subset (P.leaf_mem last)
  have hv : P.child last ∉ covered G D := fun h => (Nat.lt_irrefl _ ((hcov last).mp h))
  have hvF : P.child last ∈ fresh G D (P.leaf last) := by
    apply (mem_fresh G).mpr ⟨?_,hv⟩
    exact ((mem_fresh G).mp (by simp [P.split] : P.child last ∈ fresh G C (P.leaf last))).1
  have hp := card_pos.mpr ⟨P.child last,hvF⟩
  let E := insert (P.leaf last) D
  have hE' : Expands G C E := hE.step hlast hp
  have hEcard : E.card = C.card + (m+1) := by
    change (insert (P.leaf last) D).card = _
    rw [card_insert_expanded G hp,hD]
    omega
  have hcover (i : Fin n) : P.child i ∈ covered G E := by
    by_cases hi : i.val < 2*m
    · exact covered_mono G (subset_insert ..) ((hcov i).mpr hi)
    · rw [show i = last from Fin.ext (by dsimp [last]; omega)]
      exact expand_cover_fresh G hlast hvF
  have hchild : univ.map P.child ⊆ dead G E :=
    P.all_children_dead hE' hcover (fun i => (hclosed i).trans (fun v hv => by
      obtain ⟨j,-,rfl⟩ := mem_map.mp hv
      exact hcover j)) (fun i hi => by
      rcases mem_insert.mp hi with hi | hi
      · exact P.child_out i (hi.symm ▸ P.leaf_mem _)
      · rcases hcore _ hi with hi | ⟨j,hj⟩
        · exact P.child_out i (sub_covered G C hi)
        · exact P.child_out i (hj.symm ▸ P.leaf_mem _))
  let R := univ.image P.leaf
  obtain ⟨hR,hdisj,hdead⟩ := P.old_cycle_leaves hE' hcover
  change R.card = n at hR
  change Disjoint (dead G C) R at hdisj
  change R \ E ⊆ dead G E at hdead
  have hI : (R ∩ E).card ≤ m + 1 := by
    let s (i : Fin m) := P.leaf ⟨2*i.val,by omega⟩
    have hsub : R ∩ E ⊆ insert (P.leaf last) (univ.image s) := by
      intro v hv
      rcases mem_insert.mp (mem_inter.mp hv).2 with rfl | hvE
      · exact mem_insert_self ..
      rcases hcore _ hvE with hvC | ⟨i,hi⟩
      · obtain ⟨j,-,rfl⟩ := mem_image.mp (mem_inter.mp hv).1
        have hz := fresh_card_zero G hvC
        simp only [P.split] at hz
        exact ((notMem_empty (P.child j)) ((card_eq_zero.mp hz) ▸ mem_insert_self ..)).elim
      · exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩)
    have h1 := card_le_card hsub
    have h2 := card_insert_le (P.leaf last) (univ.image s)
    have h3 : (univ.image s).card ≤ m := by simpa using (card_image_le (s := univ) (f := s))
    omega
  have hrd := card_sdiff_add_card_inter R E
  let K := univ.map P.child ∪ (R \ E)
  have hK : K ⊆ dead G E := union_subset hchild hdead
  have hdisjK : Disjoint (dead G C) K := disjoint_union_right.mpr
    ⟨Finset.disjoint_left.mpr (fun v hv ha => by
      obtain ⟨i,-,rfl⟩ := mem_map.mp ha
      exact P.child_out i ((mem_dead G).mp hv).1),
      hdisj.mono_right sdiff_subset⟩
  have hcardK : K.card = n + (R \ E).card := by
    rw [show K = _ from rfl,card_union_of_disjoint,card_map,card_univ,Fintype.card_fin]
    rw [Finset.disjoint_left]
    intro v hv hr
    obtain ⟨i,-,rfl⟩ := mem_map.mp hv
    obtain ⟨j,-,he⟩ := mem_image.mp (mem_sdiff.mp hr).1
    exact P.child_out i (he ▸ P.leaf_mem j)
  have hM := hE'.dead_count hK hdisjK
  have hN := P.cycle_cover_count hE' n le_rfl (fun i _ => hcover i)
  exact hE'.progress (by omega) (by unfold credit; omega)

/-- Finish an odd saw cycle by a two-split at a vertex outside the list of
cycle leaves. It adds the last child and one vertex off the cycle. -/
private theorem odd_escape_progress (m : ℕ) (hm : 2*m+1 = n)
    (x y : V) (hy : y ∉ covered G C) (hyA : y ∉ univ.map P.child)
    (hxR : ∀ i, x ≠ P.leaf i)
    (hx : x ∈ covered G C ∨ ∃ i : Fin n, i.val < 2*m ∧ x = P.child i)
    (hxy : G.Adj x y) (hxl : G.Adj x (P.child ⟨2*m,by omega⟩)) : Progress G C := by
  have hn := P.length_le
  obtain ⟨D,hE,hD,hcov,hcore⟩ := P.evenly_expand m (by omega)
  let last : Fin n := ⟨2*m,by omega⟩
  have hprefix (i : Fin n) : P.child i ∈ covered G D ↔ i.val < 2*m := by
    rw [hcov]
    constructor
    · intro hi
      obtain ⟨j,-,hj⟩ := mem_biUnion.mp ((mem_union.mp hi).resolve_left (P.child_out i))
      simp only [mem_insert,mem_singleton,P.child.injective.eq_iff,Fin.ext_iff] at hj
      omega
    · intro hi
      let j : Fin m := ⟨i.val / 2,by omega⟩
      apply mem_union_right
      refine mem_biUnion.mpr ⟨j,mem_univ _,?_⟩
      simp only [mem_insert,mem_singleton,P.child.injective.eq_iff,Fin.ext_iff]
      dsimp [j]
      omega
  have hxD : x ∈ covered G D := by
    rcases hx with hx | ⟨i,hi,rfl⟩
    · exact hE.cover_subset hx
    · exact (hprefix i).mpr hi
  have hl : P.child last ∈ fresh G D x := (mem_fresh G).mpr ⟨hxl, by
    rw [hprefix]
    exact Nat.lt_irrefl _⟩
  have hyD : y ∉ covered G D := by
    rw [hcov]
    intro hh
    obtain ⟨i,-,hi⟩ := mem_biUnion.mp ((mem_union.mp hh).resolve_left hy)
    apply hyA
    rw [mem_map]
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨_,mem_univ _,rfl⟩
    · rw [mem_singleton] at hi
      exact ⟨_,mem_univ _,hi.symm⟩
  have hyF := (mem_fresh G).mpr ⟨hxy,hyD⟩
  have hp := card_pos.mpr ⟨_,hl⟩
  let E := insert x D
  have hE' : Expands G C E := hE.step hxD hp
  have hEc : E.card = C.card + m + 1 := by
    change (insert x D).card = _
    rw [card_insert_expanded G hp,hD]
  have hcovE (i : Fin n) : P.child i ∈ covered G E := by
    by_cases hi : i.val < 2*m
    · exact covered_mono G (subset_insert ..) ((hprefix i).mpr hi)
    · rw [show i = last from Fin.ext (by dsimp [last]; omega)]
      exact expand_cover_fresh G hxD hl
  let A := univ.map P.child
  have hA : A ⊆ covered G E := by
    intro v hv
    obtain ⟨i,-,rfl⟩ := mem_map.mp hv
    exact hcovE i
  have hBA : Disjoint (covered G C) (insert y A) := by
    rw [Finset.disjoint_left]
    intro v hv h
    rcases mem_insert.mp h with rfl | h
    · exact hy hv
    · obtain ⟨i,-,rfl⟩ := mem_map.mp h
      exact P.child_out i hv
  have hN := hE'.new_cover_count (insert_subset (expand_cover_fresh G hxD hyF) hA) hBA
  have hAc : A.card = n := by simp [A]
  rw [card_insert_of_notMem hyA,hAc] at hN
  let R := univ.image P.leaf
  obtain ⟨hR,hRdisj,hRdead⟩ := P.old_cycle_leaves hE' hcovE
  change R.card = n at hR
  change Disjoint (dead G C) R at hRdisj
  change R \ E ⊆ dead G E at hRdead
  have hRS : Disjoint R C := by
    rw [Finset.disjoint_left]
    intro v hv hc
    obtain ⟨i,-,rfl⟩ := mem_image.mp hv
    have hz := fresh_card_zero G hc
    rw [P.split] at hz
    exact (notMem_empty (P.child i)) (card_eq_zero.mp hz ▸ mem_insert_self ..)
  have hsub : R ∩ E ⊆ D := by
    intro v hv
    rcases mem_insert.mp (mem_inter.mp hv).2 with rfl | h
    · obtain ⟨i,-,hi⟩ := mem_image.mp (mem_inter.mp hv).1
      exact (hxR i hi.symm).elim
    · exact h
  have hI : (R ∩ E).card + C.card ≤ D.card := by
    rw [← card_union_of_disjoint (hRS.mono_left inter_subset_left)]
    exact card_le_card (union_subset hsub hE.core_subset)
  have hpart := card_sdiff_add_card_inter R E
  have hM := hE'.dead_count hRdead (hRdisj.mono_right sdiff_subset)
  exact hE'.progress (by omega) (by unfold credit; omega)


private theorem rotate_mem_child (j : Fin n) (v : V) :
    v ∈ univ.map (P.rotate j).child ↔ v ∈ univ.map P.child := by
  simp only [mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i+j,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨i-j,?_⟩
    change P.child (i-j+j) = v
    let : NeZero n := ⟨Nat.ne_of_gt (by have := P.length_le; omega)⟩
    exact (sub_add_cancel i j).symm ▸ hi

private theorem successive_adj_of_two_touches
    (hd : ∀ v, 5 ≤ G.degree v) (hn : ¬ Progress G C)
    (ht : ∀ i, (touching G C (P.child i)).card = 2) (i : Fin n) :
    G.Adj (P.child i) (P.child (cycleSucc i)) := by
  by_contra ha
  let r := P.leaf i
  let v := P.child i
  let w := P.child (cycleSucc i)
  have hvw : v ≠ w := (P.split_adj i).1
  have hfr : fresh G C r = {v,w} := P.split i
  have h2 : (fresh G C r).card = 2 := by rw [hfr]; simp [hvw]
  have hp : 0 < (fresh G C r).card := by omega
  have hr := P.leaf_mem i
  have hE := (Expands.refl (G := G) C).step hr hp
  have hvr : v ∈ fresh G C r := hfr ▸ mem_insert_self ..
  have hv : v ∈ covered G (insert r C) := expand_cover_fresh G hr hvr
  have he : fresh G (insert r C) v = fresh G C v := by
    rw [fresh_expand G hr,hfr]
    apply sdiff_eq_left.mpr
    rw [Finset.disjoint_left]
    intro u hu h
    have hadj := ((mem_fresh G).mp hu).1
    rcases mem_insert.mp h with rfl | he
    · exact G.irrefl hadj
    · obtain rfl := mem_singleton.mp he
      exact ha hadj
  have hpart := touching_partition G C v
  have hvt : (touching G C v).card = 2 := ht i
  have hv5 := hd v
  have h3 : 3 ≤ (fresh G (insert r C) v).card := by rw [he]; omega
  have hpv : 0 < (fresh G (insert r C) v).card := by omega
  have h0 := (Expands.refl (G := G) C).step_gain hr hp
  have h1 := hE.step_gain hv hpv
  have hc := card_insert_expanded G hp
  have hc' := card_insert_expanded G hpv
  dsimp only [r,v] at h2 h3 h0 h1 hc hc'
  have hP := (hE.step hv hpv)
  change Expands G C (insert (P.child i) (insert (P.leaf i) C)) at hP
  exact hn (hP.progress (by omega) (by omega))

private theorem only_cycle_contacts (m : ℕ) (hm : 2*m+1 = n)
    (hg : (splitGraph G C).girth = n) (hd : ∀ v, 5 ≤ G.degree v)
    (hs : ∀ r ∈ covered G C, (fresh G C r).card ≤ 2) (hn : ¬ Progress G C)
    (i : Fin n) : (touching G C (P.child i)).card = 2 := by
  have hlen := P.length_le
  let Q := P.rotate i
  let z : Fin n := ⟨0,by omega⟩
  let l : Fin n := ⟨2*m,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  have hzi : z+i = i := Fin.ext (by simp [Fin.val_add,z,Nat.mod_eq_of_lt i.isLt])
  have hz : Q.child z = P.child i := congrArg P.child hzi
  have hzo : cycleSucc z = o := Fin.ext (by simp [successor_val,z,o,show 1 < n by omega])
  have hlz : cycleSucc l = z := Fin.ext (by simp [successor_val,l,z,← hm])
  have hlF : Q.child z ∈ fresh G C (Q.leaf l) := by simp [Q.split,hlz]
  have hzF : Q.child z ∈ fresh G C (Q.leaf z) := by simp [Q.split]
  have hct (r : V) (hr : r ∈ touching G C (Q.child z)) :
      r = Q.leaf z ∨ r = Q.leaf l := by
    obtain ⟨ha,hrB⟩ := (mem_touching G).mp hr
    have hrf : Q.child z ∈ fresh G C r := (mem_fresh G).mpr ⟨ha.symm,Q.child_out z⟩
    have hf2 : (fresh G C (Q.leaf z)).card = 2 := by
      rw [Q.split]
      exact card_pair_eq_two_iff.mpr (fun he => Q.next_ne z (Q.child.injective he).symm)
    have hr2 := (two_split_contacts G hd hs hn (Q.leaf_mem z) hf2 hzF).2 r hr
    have hnon : 0 < ((fresh G C r).erase (Q.child z)).card := by
      rw [card_erase_of_mem hrf,hr2]; decide
    obtain ⟨y,hy⟩ := card_pos.mp hnon
    obtain ⟨hyz,hyf⟩ := mem_erase.mp hy
    have hrF := (eq_of_subset_of_card_le
      (insert_subset hrf (singleton_subset_iff.mpr hyf)) (by simp [hr2,hyz.symm])).symm
    have hyC := ((mem_fresh G).mp hyf).2
    by_cases hY : y ∈ univ.map Q.child
    · obtain ⟨j,-,rfl⟩ := mem_map.mp hY
      have hjz : j ≠ z := fun he => hyz (congrArg Q.child he)
      have hja : (splitGraph G C).Adj (Q.child z) (Q.child j) := ⟨hyz.symm,r,hrB,hrF⟩
      by_cases hjl : j = l
      · right
        have hlf : fresh G C (Q.leaf l) = {Q.child z,Q.child l} := by rw [Q.split,hlz,pair_comm]
        exact split_unique G hn hrB (Q.leaf_mem l) (hjl ▸ hyz.symm) (hjl ▸ hrF) hlf
      by_cases hjo : j = o
      · left
        have hzf : fresh G C (Q.leaf z) = {Q.child z,Q.child o} := by rw [Q.split,hzo]
        exact split_unique G hn hrB (Q.leaf_mem z) (hjo ▸ hyz.symm) (hjo ▸ hrF) hzf
      have hj2 : 2 ≤ j.val := by
        by_contra! h
        have h0 : j.val ≠ 0 := fun he => hjz (Fin.ext he)
        have h1 : j.val ≠ 1 := fun he => hjo (Fin.ext he)
        omega
      have hjn : j.val + 1 < n := by
        by_contra! h
        exact hjl (Fin.ext (by dsimp [l]; omega))
      exact (Q.no_chord_from_zero hg z j rfl hj2 hjn hja).elim
    · let S := Q.rotate (z-l)
      have hrot : S.child l = Q.child z := by
        change Q.child (l+(z-l)) = _
        let : NeZero n := ⟨by omega⟩
        rw [add_comm l,sub_add_cancel]
      have hyS : y ∉ univ.map S.child := fun h => hY ((Q.rotate_mem_child _ _).mp h)
      have hrS (j : Fin n) : r ≠ S.leaf j := by
        intro he
        have hj := S.split j
        rw [← he] at hj
        have hyj : y ∈ ({S.child j,S.child (cycleSucc j)} : Finset V) := hj ▸ hyf
        apply hyS
        rcases mem_insert.mp hyj with rfl | h
        · exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
        · exact mem_map.mpr ⟨_,mem_univ _,(mem_singleton.mp h).symm⟩
      have hE := S.odd_escape_progress m hm r y hyC hyS hrS (.inl hrB) ((mem_fresh G).mp hyf).1
        (hrot.symm ▸ ha.symm)
      exact (hn hE).elim
  have he : touching G C (Q.child z) = {Q.leaf z,Q.leaf l} := by
    ext r
    simp only [mem_insert,mem_singleton]
    refine ⟨hct r,?_⟩
    rintro (rfl | rfl)
    · exact (mem_touching G).mpr ⟨((mem_fresh G).mp hzF).1.symm,Q.leaf_mem z⟩
    · exact (mem_touching G).mpr ⟨((mem_fresh G).mp hlF).1.symm,Q.leaf_mem l⟩
  have hzl : z ≠ l := fun h => by
    have h' := congrArg Fin.val h
    dsimp [z,l] at h'
    omega
  rw [← hz,he]
  exact card_pair_eq_two_iff.mpr (fun h => hzl (Q.leaf_injective h))

include P in
private theorem odd_progress (m : ℕ) (hm : 2*m+1 = n)
    (hg : (splitGraph G C).girth = n) (hd : ∀ v, 5 ≤ G.degree v)
    (hs : ∀ r ∈ covered G C, (fresh G C r).card ≤ 2) : Progress G C := by
  by_contra hn
  have hlen := P.length_le
  by_cases hclosed : ∀ i, fresh G C (P.child i) ⊆ univ.map P.child
  · by_cases hM : 2 ≤ m
    · exact hn (P.closed_odd_progress m hm hM hclosed)
    let z : Fin n := ⟨0,by omega⟩
    have hsub : fresh G C (P.child z) ⊆ (univ.map P.child).erase (P.child z) := by
      intro v hv
      exact mem_erase.mpr ⟨((mem_fresh G).mp hv).1.ne.symm,hclosed z hv⟩
    have hn' := card_le_card hsub
    rw [card_erase_of_mem (mem_map.mpr ⟨z,mem_univ _,rfl⟩),card_map,card_univ,Fintype.card_fin] at hn'
    have ht := P.only_cycle_contacts m hm hg hd hs hn z
    have hf := touching_partition G C (P.child z)
    have hdeg := hd (P.child z)
    omega
  · push Not at hclosed
    obtain ⟨i,hi⟩ := hclosed
    obtain ⟨y,hyF,hyA⟩ := not_subset.mp hi
    let Q := P.rotate i
    let z : Fin n := ⟨0,by omega⟩
    let l : Fin n := ⟨2*m,by omega⟩
    have hz : Q.child z = P.child i := congrArg P.child (Fin.ext (by
      simp [Fin.val_add,z,Nat.mod_eq_of_lt i.isLt]))
    have hl : cycleSucc l = z := Fin.ext (by simp [successor_val,l,z,← hm])
    have htouch := Q.only_cycle_contacts m hm hg hd hs hn
    have hadj := Q.successive_adj_of_two_touches hd hn htouch l
    rw [hl] at hadj
    have hyQ : y ∉ univ.map Q.child := fun h => hyA ((P.rotate_mem_child _ _).mp h)
    have hxR (j : Fin n) : Q.child z ≠ Q.leaf j := fun h => Q.child_out z (h ▸ Q.leaf_mem j)
    have hy := (mem_fresh G).mp hyF
    exact hn (Q.odd_escape_progress m hm (Q.child z) y hy.2 hyQ hxR
      (.inr ⟨z,by dsimp [z]; omega,rfl⟩) (hz.symm ▸ hy.1) hadj.symm)


end SawCycle

/-- O2 and Lemma 1 of Griggs–Wu. When an endpoint admits neither of the
local O2 moves, the graph of two-splits contains a saw cycle. A shortest
cycle supplies disjoint splits and the newly dead leaves that pay for them. -/
public theorem two_split {C : Finset V} {r : V} (hd : ∀ v, 5 ≤ G.degree v)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 2)
    (hr : r ∈ covered G C) (hf : (fresh G C r).card = 2) : Progress G C := by
  classical
  by_contra hn
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hf
  have ha : (splitGraph G C).Adj a b := ⟨hab,r,hr,he⟩
  obtain ⟨n,hn3,hg,⟨f⟩⟩ := exists_split_cycle G hd hs hn ha
  let P := SawCycle.ofCopy hn3 f
  by_cases h : Even n
  · exact hn (P.even_progress h)
  · have ho := Nat.not_even_iff_odd.mp h
    obtain ⟨m,hm⟩ := ho
    exact hn (P.odd_progress m hm.symm hg.symm hd hs)

end ManyLeaves.Literature.GriggsWu
