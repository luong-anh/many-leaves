module

public import ManyLeaves.External.GriggsWu.LowContacts
import Mathlib.Combinatorics.Enumerative.DoubleCounting

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem second_layer_absent {D X : Finset V} {a : V}
    (ha : a ∈ X.biUnion (fresh G D)) : a ∉ covered G D := by
  obtain ⟨x,-,hx⟩ := mem_biUnion.mp ha
  exact ((mem_fresh G).mp hx).2

private theorem first_layer_dies {D E X : Finset V} {x : V} (hE : Expands G D E)
    (hX : X ⊆ covered G D) (hs : ∀ w ∈ X, (fresh G D w).card = 2)
    (hcap : X.biUnion (fresh G D) ⊆ covered G E) (havoid : X.erase x ⊆ Eᶜ) :
    (dead G D).card + (X.erase x).card ≤ (dead G E).card := by
  have hk : X.erase x ⊆ dead G E := by
    intro w hw
    have hwX := (mem_erase.mp hw).2
    exact dead_of_fresh_subset G hE.core_subset (hE.cover_subset (hX hwX))
      (mem_compl.mp (havoid hw)) (fun _ hf => hcap (mem_biUnion.mpr ⟨w,hwX,hf⟩))
  have hdisj : Disjoint (dead G D) (X.erase x) := by
    rw [Finset.disjoint_left]
    intro w hw hz
    have hz := hs w (mem_erase.mp hz).2
    rw [(mem_dead G).mp hw |>.2.2] at hz
    simp at hz
  exact hE.dead_count hk hdisj

private theorem equal_pairs_progress {C D X : Finset V}
    (hE : Expands G C D) (hD : D.card = C.card + 2)
    (hB : credit G C - 1 ≤ credit G D) (hX : X ⊆ covered G D) (hX3 : X.card = 3)
    (hs : ∀ w ∈ X, (fresh G D w).card = 2) (hA2 : (X.biUnion (fresh G D)).card = 2) :
    Progress G C := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < X.card)
  have hp : 0 < (fresh G D x).card := by rw [hs x hx]; decide
  have hF := (Expands.refl (G := G) D).step (hX hx) hp
  have hcap : X.biUnion (fresh G D) ⊆ covered G (insert x D) := by
    have he : fresh G D x = X.biUnion (fresh G D) :=
      eq_of_subset_of_card_le (fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩) (by rw [hs x hx,hA2])
    exact he ▸ expand_cover_fresh G (hX hx)
  have havoid : X.erase x ⊆ (insert x D)ᶜ := by
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    have hwD : w ∉ D := fun h => by
      have hz := fresh_card_zero G h
      rw [hs w hw] at hz
      exact (by decide : (2 : ℕ) ≠ 0) hz
    exact mem_compl.mpr (by simp [hne,hwD])
  have hM := first_layer_dies G hF hX hs hcap havoid
  have hN := covered_card_expand G (hX hx)
  have hc := card_insert_expanded G hp
  rw [hs x hx] at hN
  rw [card_erase_of_mem hx] at hM
  exact (hE.trans hF).progress (by omega) (by unfold credit at hB ⊢; omega)

/-- Three pairs on three vertices with at least two incidences at each
vertex give exactly two incidences at every vertex. -/
private theorem three_pairs_degrees {D X : Finset V} (hX : X.card = 3)
    (hs : ∀ w ∈ X, (fresh G D w).card = 2)
    (hA : (X.biUnion (fresh G D)).card = 3)
    (ht : ∀ a ∈ X.biUnion (fresh G D),
      touching G D a = X.filter (G.Adj a) ∧ 2 ≤ (touching G D a).card) :
    ∀ a ∈ X.biUnion (fresh G D), (touching G D a).card = 2 := by
  classical
  let A := X.biUnion (fresh G D)
  let R (w a : V) := a ∈ fresh G D w
  have hab (w : V) (hw : w ∈ X) : A.bipartiteAbove R w = fresh G D w := by
    ext a
    rw [mem_bipartiteAbove R]
    exact ⟨And.right,fun ha => ⟨mem_biUnion.mpr ⟨w,hw,ha⟩,ha⟩⟩
  have hbe (a : V) (ha : a ∈ A) : X.bipartiteBelow R a = touching G D a := by
    rw [(ht a ha).1]
    ext w
    simp only [mem_bipartiteBelow,R,mem_filter,mem_fresh,second_layer_absent G ha,
      not_false_eq_true,and_true]
    exact and_congr_right (fun _ => ⟨Adj.symm,Adj.symm⟩)
  have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := X) (t := A)
  have h6 : ∑ w ∈ X, (A.bipartiteAbove R w).card = 6 := by
    calc
      _ = ∑ _w ∈ X, (2 : ℕ) := sum_congr rfl (fun w hw => (congrArg card (hab w hw)).trans (hs w hw))
      _ = 6 := by simp [hX]
  rw [h6] at he
  intro a ha
  have hl := (ht a ha).2
  have hle := sum_le_sum (s := A.erase a) (f := fun _ => 2)
    (g := fun b => (X.bipartiteBelow R b).card) (fun b hb => by
      have hbA := (mem_erase.mp hb).2
      rw [hbe b hbA]
      exact (ht b hbA).2)
  have hcount := sum_erase_add A (fun b => (X.bipartiteBelow R b).card) ha
  rw [← he,hbe a ha] at hcount
  change A.card = 3 at hA
  simp only [sum_const,nsmul_eq_mul] at hle
  change (A.erase a).card * 2 ≤ _ at hle
  rw [card_erase_of_mem ha,hA] at hle
  omega

private theorem common_parent {D X : Finset V} {a b : V}
    (hX : X.card = 3) (hs : ∀ w ∈ X, (fresh G D w).card = 2)
    (ha : a ∈ X.biUnion (fresh G D)) (hb : b ∈ X.biUnion (fresh G D)) (hab : a ≠ b)
    (ha' : touching G D a = X.filter (G.Adj a)) (hb' : touching G D b = X.filter (G.Adj b))
    (hat : 2 ≤ (touching G D a).card) (hbt : 2 ≤ (touching G D b).card) :
    ∃ x ∈ X, fresh G D x = {a,b} := by
  have hsub : touching G D a ∪ touching G D b ⊆ X := by
    rw [ha',hb']
    exact union_subset (filter_subset ..) (filter_subset ..)
  have hc := card_le_card hsub
  have hU := card_union_add_card_inter (touching G D a) (touching G D b)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (touching G D a ∩ touching G D b).card)
  obtain ⟨hxa,hxb⟩ := mem_inter.mp hx
  have hxX := hsub (mem_union_left _ hxa)
  have hl : a ∈ fresh G D x :=
    (mem_fresh G).mpr ⟨((mem_touching G).mp hxa).1.symm,second_layer_absent G ha⟩
  have hr : b ∈ fresh G D x :=
    (mem_fresh G).mpr ⟨((mem_touching G).mp hxb).1.symm,second_layer_absent G hb⟩
  exact ⟨x,(hxX), (eq_of_subset_of_card_le (insert_subset hl (singleton_subset_iff.mpr hr))
    (by rw [hs x hxX]; simp [hab])).symm⟩

private theorem pair_children_adj_degree {C D : Finset V} {a b x : V}
    (hn : ¬ Progress G C) (hE : Expands G C D)
    (hD : D.card = C.card + 2) (hB : credit G C - 1 ≤ credit G D)
    (hx : x ∈ covered G D) (hf : fresh G D x = {a,b}) (hab : a ≠ b)
    (hat : (touching G D a).card = 2) (hd : 5 ≤ G.degree a) :
    G.Adj a b ∧ G.degree a = 5 := by
  have hp : 0 < (fresh G D x).card := by simp [hf]
  have htwo : (fresh G D x).card = 2 := by simp [hf,hab]
  have ha : a ∈ covered G (insert x D) := expand_cover_fresh G hx (by simp [hf])
  have hF := (Expands.refl (G := G) D).step hx hp
  have hs : (fresh G (insert x D) a).card ≤ 2 := by
    by_contra! h
    have hp' : 0 < (fresh G (insert x D) a).card := by omega
    have hcount := card_insert_expanded G hp
    have hcount' := card_insert_expanded G hp'
    have h1 := (Expands.refl (G := G) D).step_gain hx hp
    have h2 := hF.step_gain ha hp'
    exact hn ((hE.trans (hF.step ha hp')).progress (by omega) (by omega))
  have he : fresh G (insert x D) a = (fresh G D a).erase b := by
    rw [fresh_expand G hx,hf]
    ext v
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or,mem_erase]
    have hne (h : v ∈ fresh G D a) : v ≠ a := ((mem_fresh G).mp h).1.ne.symm
    tauto
  have hpart := touching_partition G D a
  have ho : b ∉ covered G D := ((mem_fresh G).mp (by simp [hf] : b ∈ fresh G D x)).2
  by_cases h : b ∈ fresh G D a
  · rw [he,card_erase_of_mem h] at hs
    exact ⟨((mem_fresh G).mp h).1,by omega⟩
  · rw [he,erase_eq_of_notMem h] at hs
    omega

private theorem triangle_progress {C : Finset V} {u r : V}
    (hd : ∀ v, 5 ≤ G.degree v) (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hn : ¬ Progress G C) (hu : u ∉ covered G C) (hr : r ∈ touching G C u)
    {D X A : Finset V} (hDef : D = insert u (insert r C))
    (hE : Expands G C D) (hD : D.card = C.card + 2)
    (hB : credit G C - 1 ≤ credit G D) (hcov : covered G D = covered G C ∪ insert u X)
    (hXu : X = fresh G C u) (hX : X.card = 3)
    (hS : ∀ w ∈ X, (fresh G D w).card = 2)
    (hA : A = X.biUnion (fresh G D)) (hA3 : A.card = 3)
    (ht : ∀ a ∈ A, touching G D a = X.filter (G.Adj a) ∧ 2 ≤ (touching G D a).card) :
    Progress G C := by
  have hXB : X ⊆ covered G D := fun _ h => by simp [hcov,h]
  have hAc (v : V) (hv : v ∈ A) : v ∉ covered G D :=
    second_layer_absent G (hA ▸ hv)
  have hTouch : ∀ v ∈ A, (touching G D v).card = 2 := by
    subst A
    exact three_pairs_degrees G hX hS hA3 ht
  have hParents (a b : V) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
      ∃ x ∈ X, fresh G D x = {a,b} :=
    common_parent G hX hS (hA ▸ ha) (hA ▸ hb) hab
      (ht a ha).1 (ht b hb).1 (ht a ha).2 (ht b hb).2
  have hPair (a b : V) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
      G.Adj a b ∧ G.degree a = 5 := by
    obtain ⟨x,hx,hf⟩ := hParents a b ha hb hab
    exact pair_children_adj_degree G hn hE hD hB (hXB hx) hf hab (hTouch a ha) (hd a)
  obtain ⟨a,b,c,hab,hac,hbc,hABC⟩ := card_eq_three.mp hA3
  have ha : a ∈ A := by simp [hABC]
  have hb : b ∈ A := by simp [hABC]
  have hct : c ∈ A := by simp [hABC]
  have hAB : G.Adj a b := (hPair a b ha hb hab).1
  have hAC : G.Adj a c := (hPair a c ha hct hac).1
  have hFa : (fresh G D a).card = 3 := by
    have h := touching_partition G D a
    rw [hTouch a ha,(hPair a b ha hb hab).2] at h
    omega
  have hf_other (w : V) (hw : w ∈ A) (hwa : w ≠ a) : (fresh G D w).card = 3 := by
    have h := touching_partition G D w
    rw [hTouch w hw,(hPair w a hw ha hwa).2] at h
    omega
  have hgrab : ¬ fresh G D a ⊆ A := by
    intro h
    have hsub : fresh G D a ⊆ A.erase a := fun v hv =>
      mem_erase.mpr ⟨((mem_fresh G).mp hv).1.ne.symm,h hv⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem ha,hA3,hFa] at hle
    omega
  obtain ⟨g,hgF,hgA⟩ := not_subset.mp hgrab
  have hgD := ((mem_fresh G).mp hgF).2
  have hgC : g ∉ covered G C := fun h => hgD (hE.cover_subset h)
  have hga : g ≠ a := fun h => hgA (h ▸ ha)
  have hgb : g ≠ b := fun h => hgA (h ▸ hb)
  have hgc : g ≠ c := fun h => hgA (h ▸ hct)
  have hFaEq : fresh G D a = {b,c,g} := by
    have hbot := (mem_fresh G).mpr ⟨hAB,hAc b hb⟩
    have hcot := (mem_fresh G).mpr ⟨hAC,hAc c hct⟩
    exact (eq_of_subset_of_card_le (insert_subset hbot (insert_subset hcot (singleton_subset_iff.mpr hgF)))
      (by simp [card_insert_of_notMem, hbc, hgb.symm, hgc.symm, hFa])).symm
  obtain ⟨x,hx,hFx⟩ := hParents a b ha hb hab
  have hxB := hXB hx
  have hp : 0 < (fresh G D x).card := by rw [hS x hx]; decide
  let L := insert x D
  let E := insert a L
  have hEL : Expands G D L := (Expands.refl (G := G) D).step hxB hp
  have haL : a ∈ covered G L := expand_cover_fresh G hxB (by simp [hFx])
  have hfL : fresh G L a = {c,g} := by
    change fresh G (insert x D) a = _
    rw [fresh_expand G hxB,hFx,hFaEq]
    ext v
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl | h,hne⟩
      · exact (hne (.inr rfl)).elim
      · exact h
    · rintro (rfl | rfl)
      · exact ⟨.inr (.inl rfl),fun h => h.elim hac.symm hbc.symm⟩
      · exact ⟨.inr (.inr rfl),fun h => h.elim hga hgb⟩
  have hpL : 0 < (fresh G L a).card := by simp [hfL]
  have hEE : Expands G D E := hEL.step haL hpL
  have hEcard : E.card = D.card + 2 := by
    change (insert a L).card = _
    rw [card_insert_expanded G hpL]
    change (insert x D).card + 1 = _
    rw [card_insert_expanded G hp]
  have hEcov : covered G E = covered G D ∪ insert g A := by
    change covered G (insert a (insert x D)) = _
    rw [covered_expand G haL,covered_expand G hxB,hFx,hfL,hABC]
    ext v
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have hEorder : (covered G E).card = (covered G D).card + 4 := by
    rw [hEcov,card_union_of_disjoint]
    · rw [card_insert_of_notMem hgA,hA3]
    · rw [Finset.disjoint_left]
      intro w hw hm
      rcases mem_insert.mp hm with rfl | hm
      · exact hgD hw
      · exact hAc w hm hw
  let K := X.erase x
  have hKcard : K.card = 2 := by rw [show K = _ from rfl,card_erase_of_mem hx,hX]
  have hK : K ⊆ dead G E := by
    intro v hv
    obtain ⟨hvx,hvX⟩ := mem_erase.mp hv
    have hvD : v ∉ D := fun h => by
      have hh := fresh_card_zero G h
      rw [hS v hvX] at hh
      exact (by decide : (2 : ℕ) ≠ 0) hh
    have hva : v ≠ a := fun h => hAc a ha (h ▸ hXB hvX)
    refine dead_of_fresh_subset G hEE.core_subset (hEE.cover_subset (hXB hvX))
      (by simp [E,L,hva,hvx,hvD]) ?_
    intro w hw
    rw [hEcov]
    exact mem_union_right _ (mem_insert_of_mem (hA ▸ mem_biUnion.mpr ⟨v,hvX,hw⟩))
  have hKdisj : Disjoint (dead G D) K := by
    rw [Finset.disjoint_left]
    intro w hw hv
    have hz := hS w (mem_erase.mp hv).2
    rw [(mem_dead G).mp hw |>.2.2] at hz
    simp at hz
  have enough {w : V} (hw : w ∈ dead G E) (hwD : w ∉ dead G D) (hwK : w ∉ K) :
      Progress G C := by
    have hM := hEE.dead_count (insert_subset hw hK) (by
      rw [Finset.disjoint_left]
      intro v hv hm
      rcases mem_insert.mp hm with rfl | hm
      · exact hwD hv
      · exact Finset.disjoint_left.mp hKdisj hv hm)
    rw [card_insert_of_notMem hwK,hKcard] at hM
    exact (hE.trans hEE).progress (by omega) (by unfold credit at hB ⊢; omega)
  have hgE : g ∈ covered G E := by simp [hEcov]
  have htg : touching G E g ⊆ {a} := by
    intro w hw
    obtain ⟨hgw,hwE⟩ := (mem_touching G).mp hw
    rw [hEcov,mem_union,mem_insert] at hwE
    rcases hwE with hwD | rfl | hwA
    · rw [hcov,mem_union,mem_insert] at hwD
      rcases hwD with hwC | rfl | hwX
      · have hfw := fresh_singleton G hgw.symm hgC (hs w hwC)
        have hwC' := fresh_not_core G ((mem_fresh G).mpr ⟨hgw.symm,hgC⟩)
        have hwr : w ≠ r := by
          intro he
          have hrf := fresh_singleton G ((mem_touching G).mp hr).1.symm hu
            (hs r ((mem_touching G).mp hr).2)
          rw [he,hrf] at hfw
          exact hgD ((singleton_inj.mp hfw) ▸ sub_covered G D (by simp [hDef]))
        have hwu : w ≠ u := fun h => hu (h ▸ hwC)
        have hwx : w ≠ x := fun h => ((mem_fresh G).mp (hXu ▸ hx)).2 (h ▸ hwC)
        have hwa : w ≠ a := fun h => hAc a ha (h ▸ hE.cover_subset hwC)
        have hwdead := dead_of_fresh_subset G (hE.trans hEE).core_subset
          ((hE.trans hEE).cover_subset hwC) (show w ∉ E by simp [E,L,hDef,hwa,hwx,hwu,hwr,hwC'])
          (show fresh G C w ⊆ covered G E by rwa [hfw,singleton_subset_iff])
        have hnD : w ∉ dead G D := fun h => by
          have hF := (mem_fresh G).mpr ⟨hgw.symm,hgD⟩
          rw [(mem_dead G).mp h |>.2.2] at hF
          exact notMem_empty _ hF
        have hnK : w ∉ K := fun h => ((mem_fresh G).mp (hXu ▸ (mem_erase.mp h).2)).2 hwC
        exact (hn (enough hwdead hnD hnK)).elim
      · exact (hgD ((mem_covered G).mpr (.inr ⟨_,by simp [hDef],hgw.symm⟩))).elim
      · exact (hgA (hA ▸ mem_biUnion.mpr ⟨w,hwX,(mem_fresh G).mpr ⟨hgw.symm,hgD⟩⟩)).elim
    · exact (G.irrefl hgw).elim
    · by_cases hwa : w = a
      · exact mem_singleton.mpr hwa
      · have hgF' : g ∈ fresh G D w := (mem_fresh G).mpr ⟨hgw.symm,hgD⟩
        have hsub : insert g (A.erase w) ⊆ fresh G D w := by
          refine insert_subset hgF' ?_
          intro v hv
          obtain ⟨hvne,hvA⟩ := mem_erase.mp hv
          exact (mem_fresh G).mpr ⟨(hPair w v hwA hvA hvne.symm).1,hAc v hvA⟩
        have he : insert g (A.erase w) = fresh G D w :=
          eq_of_subset_of_card_le hsub (by
            rw [card_insert_of_notMem (fun h => hgA (mem_erase.mp h).2),
              card_erase_of_mem hwA,hA3,hf_other w hwA hwa])
        have hwD : w ∉ D := fun h => hAc w hwA (sub_covered G D h)
        have hwx : w ≠ x := fun h => hAc w hwA (h.symm ▸ hxB)
        have hdead : w ∈ dead G E :=
          dead_of_fresh_subset G hEE.core_subset (by simp [hEcov,hwA])
            (by simp [E,L,hwa,hwx,hwD]) (by
              rw [← he,hEcov]
              exact subset_trans (insert_subset_insert g (erase_subset ..)) subset_union_right)
        have hnD : w ∉ dead G D := fun h => hAc w hwA ((mem_dead G).mp h).1
        have hnK : w ∉ K := fun h => hAc w hwA (hXB (mem_erase.mp h).2)
        exact (hn (enough hdead hnD hnK)).elim
  have hT := card_le_card htg
  rw [card_singleton] at hT
  have hgp := touching_partition G E g
  have hG := hd g
  have hpos : 0 < (fresh G E g).card := by omega
  have hGgain := hEE.step_gain hgE hpos
  have hGgrow := card_insert_expanded G hpos
  have hM := hEE.dead_count hK hKdisj
  rw [hKcard] at hM
  have hEcredit : credit G C - 1 ≤ credit G E := by unfold credit at hB ⊢; omega
  exact (hE.trans (hEE.step hgE hpos)).progress (by omega) (by omega)

/-- O4 and Lemma 2 of Griggs–Wu. A vertex with two old contacts either
admits an immediate expansion or forces the two small configurations
of pairs at the second layer. -/
theorem two_contacts {C : Finset V} {u : V}
    (hd : ∀ v, 5 ≤ G.degree v)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hu : u ∉ covered G C) (huT : (touching G C u).card = 2) (hu5 : G.degree u = 5)
    (ht : ∀ w ∉ covered G C, 0 < (touching G C w).card → 2 ≤ (touching G C w).card) :
    Progress G C := by
  by_contra hn
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (touching G C u).card)
  obtain ⟨hE,hD,hB,hcov,hX,hS,hLayer,hA2,hA3⟩ := two_contact_layers G hd hs hn hu hr huT hu5 ht
  let X := fresh G C u
  let D := insert u (insert r C)
  let A := X.biUnion (fresh G D)
  change A.card ≤ 3 at hA3
  change 2 ≤ A.card at hA2
  by_cases h : A.card = 2
  · exact hn (equal_pairs_progress G hE hD hB (fun w hw => by simp [hcov,hw]) hX hS h)
  · exact hn (triangle_progress G hd hs hn hu hr rfl hE hD hB hcov rfl hX hS rfl
      (by omega : A.card = 3) (fun a ha => (hLayer a ha).2))


end ManyLeaves.Literature.GriggsWu
