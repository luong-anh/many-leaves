module

public import ManyLeaves.External.Simarova.DistanceTwo

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (Expands touching mem_touching touching_partition mem_fresh
  dead_of_fresh_subset card_insert_expanded)

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The distance-two expansion kills both old neighbors of the boundary
vertex other than its parent. -/
theorem distance_two_old_dead {C : Finset V} (hd : ∀ v, 6 ≤ G.degree v)
    (hn : ¬ Progress G C) {r a b : V} (hr : r ∈ covered G C)
    (ha : a ∈ fresh G C r) (hab : G.Adj a b) (hb : (touching G C b).card = 0) :
    (touching G C a).erase r ⊆ dead G (insert b (insert a (insert r C))) := by
  have haS := ((mem_fresh G).mp ha).2
  have hbS := no_contact_outside G haS hab hb
  have hSingle := (distance_two_triangle G hd hn hr ha hab hb).2.2.1
  have hEx := (distance_two_constraints G hd hn hr ha hab hb).2.1
  intro v hv
  obtain ⟨hvr,hvO⟩ := mem_erase.mp hv
  obtain ⟨hav,hvS⟩ := (mem_touching G).mp hvO
  refine dead_of_fresh_subset G hEx.core_subset (hEx.cover_subset hvS) ?_ ?_
  · simp only [mem_insert,not_or]
    exact ⟨fun e => hbS (e ▸ hvS), fun e => haS (e ▸ hvS), hvr,
      GriggsWu.fresh_not_core G ((mem_fresh G).mpr ⟨hav.symm,haS⟩)⟩
  · rw [hSingle v hvO]
    exact singleton_subset_iff.mpr (sub_covered G _ (mem_insert_of_mem (mem_insert_self _ _)))

/-- Section 3, after Lemma 5. The three extra-neighbor triples either agree
or are contained in a four-vertex clique. The latter case is handled by
expanding an extra neighbor and, when needed, its exterior neighbor. -/
theorem overlap_completion {C : Finset V} (hd : ∀ v, 6 ≤ G.degree v)
    {r a b : V} (hr : r ∈ covered G C) (ha : a ∈ fresh G C r)
    (hab : G.Adj a b) (hb : (touching G C b).card = 0) :
    let A := fresh G C a
    let P := fun t => fresh G C t \ insert a A
    let X := A.biUnion P
    3 ≤ X.card → X.card ≤ 4 →
    (∀ t ∈ A, (P t).card = 3) →
    (X.card = 4 → ∃ f ∈ X, A ⊆ G.neighborFinset f) →
    (X : Set V).Pairwise G.Adj → Progress G C := by
  intro A P X hXlow hXup hPcard hUniversal hXclique
  by_contra hn
  let S := covered G C
  let Q := insert a A
  let W := Q ∪ X
  let D := insert b (insert a (insert r C))
  let O := (touching G C a).erase r
  obtain ⟨haTouch, hAcard, _, hTriangle, hAClique, hExtra⟩ :=
    distance_two_triangle G hd hn hr ha hab hb
  obtain ⟨_, hCD, hDcard, _, _⟩ := distance_two_constraints G hd hn hr ha hab hb
  change A.card = 3 at hAcard
  change Expands G C D at hCD
  change D.card ≤ C.card + 3 at hDcard
  have haS : a ∉ S := ((mem_fresh G).mp ha).2
  have haA : a ∉ A := fun hv => ((mem_fresh G).mp hv).1.ne rfl
  have hAout : Disjoint S A := disjoint_sdiff_self_right
  have hbS : b ∉ S := no_contact_outside G haS hab hb
  have hbA : b ∈ A := (mem_fresh G).mpr ⟨hab, hbS⟩
  have haQ : a ∈ Q := mem_insert_self _ _
  have hAQ : A ⊆ Q := subset_insert _ _
  have hQcard : Q.card = 4 := by rw [show Q = insert a A by rfl, card_insert_of_notMem haA, hAcard]
  have hPsub {t : V} (ht : t ∈ A) : P t ⊆ X := subset_biUnion_of_mem _ ht
  have hXQ : Disjoint Q X := by
    rw [Finset.disjoint_left]
    intro v hv hvX
    obtain ⟨_, _, hp⟩ := mem_biUnion.mp hvX
    exact (mem_sdiff.mp hp).2 hv
  have hSX : Disjoint S X := by
    rw [Finset.disjoint_left]
    intro v hv hvX
    obtain ⟨_, _, hp⟩ := mem_biUnion.mp hvX
    exact ((mem_fresh G).mp (mem_sdiff.mp hp).1).2 hv
  have hSQ : Disjoint S Q := by
    rw [Finset.disjoint_left]
    intro v hv hQ
    rcases mem_insert.mp hQ with rfl | hA
    · exact haS hv
    · exact Finset.disjoint_left.mp hAout hv hA
  have hSW : Disjoint S W := disjoint_union_right.mpr ⟨hSQ, hSX⟩
  have hWcard : W.card = 4 + X.card := by
    change (Q ∪ X).card = _
    rw [card_union_of_disjoint hXQ, hQcard]
  have hXneighbors {v : V} (hvX : v ∈ X) : Disjoint S (G.neighborFinset v) := by
    obtain ⟨t, ht, hvP⟩ := mem_biUnion.mp hvX
    have h := (distance_two_triangle G hd hn hr ha ((mem_fresh G).mp ht).1 (hTriangle t ht).1).2.2.2.2.2
      v (mem_sdiff.mp hvP).1 (fun e => (mem_sdiff.mp hvP).2 (by rw [e]; exact haQ))
    rw [Finset.disjoint_left]
    intro w hwS hwN
    exact notMem_empty w (card_eq_zero.mp h.1 ▸
      (mem_touching G).mpr ⟨(G.mem_neighborFinset ..).mp hwN, hwS⟩)
  have hAneighbors {t : V} (ht : t ∈ A) : G.neighborFinset t ⊆ W := by
    intro v hv
    by_cases hvQ : v ∈ Q
    · exact mem_union_left _ hvQ
    have hvF : v ∈ fresh G C t := by
      refine mem_sdiff.mpr ⟨hv, fun hvS => ?_⟩
      exact notMem_empty v (card_eq_zero.mp (hTriangle t ht).1 ▸
        (mem_touching G).mpr ⟨(G.mem_neighborFinset ..).mp hv, hvS⟩)
    exact mem_union_right _ (hPsub ht (mem_sdiff.mpr ⟨hvF, hvQ⟩))
  have haneighbors : G.neighborFinset a ⊆ S ∪ Q := by
    intro v hv
    by_cases hvS : v ∈ S
    · exact mem_union_left _ hvS
    · exact mem_union_right _ (hAQ (mem_sdiff.mpr ⟨hv,hvS⟩))
  have hTripleCover {t : V} (ht : t ∈ A) :
      covered G (insert t (insert a (insert r C))) = S ∪ (Q ∪ P t) := by
    have htAdj := ((mem_fresh G).mp ht).1
    have hcov := (distance_two_constraints G hd hn hr ha htAdj (hTriangle t ht).1).2.2.2.1
    rw [hcov]
    congr 1
    have hQbase : Q ⊆ insert t (fresh G C t) := by
      refine insert_subset_iff.mpr ⟨mem_insert_of_mem ((mem_fresh G).mpr ⟨htAdj.symm,haS⟩),?_⟩
      intro v hv
      by_cases h : v = t
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem ((mem_fresh G).mpr ⟨hAClique ht hv (Ne.symm h),
          fun hs => Finset.disjoint_left.mp hAout hs hv⟩)
    apply Subset.antisymm
    · intro v hv
      by_cases hvQ : v ∈ Q
      · exact mem_union_left _ hvQ
      · exact mem_union_right _ (mem_sdiff.mpr
          ⟨(mem_insert.mp hv).resolve_left (fun e => hvQ (e ▸ hAQ ht)), hvQ⟩)
    · exact union_subset hQbase (sdiff_subset.trans (subset_insert _ _))
  have hDcover : covered G D = S ∪ (Q ∪ P b) := hTripleCover hbA
  have hrO : r ∈ touching G C a := (mem_touching G).mpr ⟨((mem_fresh G).mp ha).1.symm, hr⟩
  have hOcard : O.card = 2 := by
    change ((touching G C a).erase r).card = _
    rw [card_erase_of_mem hrO, haTouch]
  have hOS : O ⊆ S := fun _ hv => ((mem_touching G).mp (mem_of_mem_erase hv)).2
  have hOdead : O ⊆ dead G D := distance_two_old_dead G hd hn hr ha hab hb
  have hdeadCount {K : Finset V} (hDK : Expands G D K)
      (hWK : W ⊆ covered G K) (hAK : Disjoint (A.erase b) K)
      {F : Finset V} (hFX : F ⊆ X) (hFD : F ⊆ dead G K) :
      (dead G C).card + 4 + F.card ≤ (dead G K).card := by
    have hAdead : A.erase b ⊆ dead G K := by
      intro t ht
      have htA := mem_of_mem_erase ht
      refine dead_of_fresh_subset G (hCD.trans hDK).core_subset
        (hWK (mem_union_left _ (hAQ htA))) (fun h => Finset.disjoint_left.mp hAK ht h) ?_
      exact sdiff_subset.trans ((hAneighbors htA).trans hWK)
    have hOA : Disjoint O (A.erase b) := hAout.mono hOS (erase_subset _ _)
    have hOF := hSX.mono hOS hFX
    have hAF := hXQ.mono ((erase_subset b A).trans hAQ) hFX
    have hOC : Disjoint (dead G C) O :=
      (GriggsWu.touching_disjoint_dead G haS).mono_right (erase_subset _ _)
    have hdeadS : dead G C ⊆ S := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
    have hdisj : Disjoint (dead G C) (O ∪ A.erase b ∪ F) := disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨hOC, hAout.mono hdeadS (erase_subset _ _)⟩, hSX.mono hdeadS hFX⟩
    have hcount := (hCD.trans hDK).dead_count
      (union_subset (union_subset (hOdead.trans hDK.dead_subset) hAdead) hFD) hdisj
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hOF,hAF⟩),
      card_union_of_disjoint hOA, hOcard, card_erase_of_mem hbA, hAcard] at hcount
    omega
  have hAD : Disjoint (A.erase b) D := by
    rw [Finset.disjoint_left]
    intro v hv hD
    obtain ⟨hne, hvA⟩ := mem_erase.mp hv
    have hvS : v ∉ S := fun h => Finset.disjoint_left.mp hAout h hvA
    rcases mem_insert.mp hD with e | hD
    · exact hne e
    rcases mem_insert.mp hD with e | hD
    · exact haA (e ▸ hvA)
    rcases mem_insert.mp hD with e | hD
    · exact hvS (e ▸ hr)
    · exact hvS (sub_covered G C hD)
  have hAinsert {K : Finset V} {v : V} (hAK : Disjoint (A.erase b) K) (hv : v ∉ A) :
      Disjoint (A.erase b) (insert v K) := by
    rw [Finset.disjoint_left]
    intro t ht hK
    exact (mem_insert.mp hK).elim (fun e => hv (e ▸ mem_of_mem_erase ht))
      (Finset.disjoint_left.mp hAK ht)
  by_cases hThree : X.card = 3
  · have heq : P b = X := eq_of_subset_of_card_le (hPsub hbA) (by rw [hThree,hPcard b hbA])
    rw [heq] at hDcover
    have hWK : W ⊆ covered G D := hDcover ▸ subset_union_right
    have hgc := hdeadCount (Expands.refl D) hWK hAD (empty_subset _) (empty_subset _)
    have hc : (covered G D).card = (covered G C).card + 7 := by
      rw [hDcover, card_union_of_disjoint hSW, hWcard, hThree]
    exact hn (progress_of_counts G hCD (n := 7) (k := 3) (m := 4)
      (by decide) hc.ge hDcard (by simpa using hgc) (by decide))
  have hFour : X.card = 4 := by omega
  obtain ⟨f, hfX, hfA⟩ := hUniversal hFour
  have hXnotQ {v : V} (hv : v ∈ X) : v ∉ Q := fun h => Finset.disjoint_left.mp hXQ h hv
  have hfP : f ∈ P b := mem_sdiff.mpr
    ⟨(mem_fresh G).mpr ⟨((G.mem_neighborFinset ..).mp (hfA hbA)).symm,
      fun h => Finset.disjoint_left.mp hSX h hfX⟩, hXnotQ hfX⟩
  obtain ⟨p, hp⟩ := card_eq_one.mp (show (X \ P b).card = 1 by
    rw [card_sdiff_of_subset (hPsub hbA), hFour, hPcard b hbA])
  obtain ⟨hpX, hpP⟩ := mem_sdiff.mp (show p ∈ X \ P b from hp.symm ▸ mem_singleton_self p)
  have hXeq : X = insert p (P b) := by
    have := union_sdiff_of_subset (hPsub hbA)
    rw [hp, union_singleton] at this
    exact this.symm
  have hextra_cover {e : V} (heP : e ∈ P b) :
      let K := insert e D
      let H := G.neighborFinset e \ W
      Expands G D K ∧ covered G K = S ∪ (W ∪ H) ∧
        (covered G K).card = (covered G C).card + 8 + H.card ∧ K.card ≤ C.card + 4 := by
    dsimp
    have heX := hPsub hbA heP
    have hep := hXclique heX hpX (fun e => hpP (e ▸ heP))
    have hpe : p ∈ fresh G D e := by
      rw [mem_fresh, hDcover]
      exact ⟨hep, fun h => (mem_union.mp h).elim
        (fun h => Finset.disjoint_left.mp hSX h hpX)
        (fun h => (mem_union.mp h).elim (hXnotQ hpX) hpP)⟩
    have heD : e ∈ covered G D := by rw [hDcover]; exact mem_union_right _ (mem_union_right _ heP)
    have hpos := card_pos.mpr ⟨p, hpe⟩
    have heCov : covered G (insert e D) = S ∪ (W ∪ (G.neighborFinset e \ W)) := by
      rw [covered_expand G heD, hDcover]
      ext v
      constructor
      · intro hv
        rcases mem_union.mp hv with hv | hv
        · rcases mem_union.mp hv with hvS | hv
          · exact mem_union_left _ hvS
          · have hvW := union_subset subset_union_left ((hPsub hbA).trans subset_union_right) hv
            exact mem_union_right _ (mem_union_left _ hvW)
        · by_cases hvW : v ∈ W
          · exact mem_union_right _ (mem_union_left _ hvW)
          · exact mem_union_right _ (mem_union_right _
              (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((mem_fresh G).mp hv).1,hvW⟩))
      · intro hv
        rcases mem_union.mp hv with hvS | hv
        · exact mem_union_left _ (mem_union_left _ hvS)
        rcases mem_union.mp hv with hvW | hvH
        · rcases mem_union.mp hvW with hvQ | hvX
          · exact mem_union_left _ (mem_union_right _ (mem_union_left _ hvQ))
          · rw [hXeq] at hvX
            rcases mem_insert.mp hvX with rfl | hvP
            · exact mem_union_right _ hpe
            · exact mem_union_left _ (mem_union_right _ (mem_union_right _ hvP))
        by_cases hvS : v ∈ S
        · exact mem_union_left _ (mem_union_left _ hvS)
        · obtain ⟨hvN,hvW⟩ := mem_sdiff.mp hvH
          refine mem_union_right _ ((mem_fresh G).mpr ⟨(G.mem_neighborFinset ..).mp hvN,?_⟩)
          rw [hDcover]
          exact fun h => (mem_union.mp h).elim hvS (fun h =>
            hvW (union_subset subset_union_left ((hPsub hbA).trans subset_union_right) h))
    have hSH : Disjoint S (G.neighborFinset e \ W) := (hXneighbors heX).mono_right sdiff_subset
    have hc : (covered G (insert e D)).card = (covered G C).card + 8 +
        (G.neighborFinset e \ W).card := by
      rw [heCov, card_union_of_disjoint (disjoint_union_right.mpr ⟨hSW,hSH⟩),
        card_union_of_disjoint disjoint_sdiff_self_right, hWcard, hFour]
      simp [S, Nat.add_assoc]
    exact ⟨(Expands.refl D).step heD hpos, heCov, hc, by rw [card_insert_expanded G hpos]; omega⟩
  let H := G.neighborFinset f \ W
  obtain ⟨hfEx, hfCov, hfCount, hfCore⟩ := hextra_cover hfP
  change covered G (insert f D) = S ∪ (W ∪ H) at hfCov
  change (covered G (insert f D)).card = (covered G C).card + 8 + H.card at hfCount
  have hfAW : W ⊆ covered G (insert f D) := hfCov ▸ subset_union_left.trans subset_union_right
  have hfAD := hAinsert hAD (fun h => hXnotQ hfX (hAQ h))
  have hfDeadCount := hdeadCount hfEx hfAW hfAD (empty_subset _) (empty_subset _)
  simp only [card_empty, Nat.add_zero] at hfDeadCount
  by_cases hMany : 2 ≤ H.card
  · exact hn (progress_of_counts G (hCD.trans hfEx) (n := 10) (k := 4) (m := 4)
      (by decide) (by omega) hfCore hfDeadCount (by decide))
  have hXNoa {e : V} (heX : e ∈ X) : ¬ G.Adj e a := by
    intro h
    exact hXnotQ heX (hAQ ((mem_fresh G).mpr ⟨h.symm,
      fun hs => Finset.disjoint_left.mp hSX hs heX⟩))
  by_cases hZero : H.card = 0
  · obtain ⟨t, ht, hpT⟩ := mem_biUnion.mp hpX
    have heNotSub : ¬ P b ⊆ P t := by
      intro h
      have heq := eq_of_subset_of_card_le h (by rw [hPcard b hbA,hPcard t ht])
      exact hpP (heq.symm ▸ hpT)
    obtain ⟨e, heP, heT⟩ := not_subset.mp heNotSub
    have heX := hPsub hbA heP
    have heS : e ∉ S := fun h => Finset.disjoint_left.mp hSX h heX
    have het : ¬ G.Adj e t := fun h =>
      heT (mem_sdiff.mpr ⟨(mem_fresh G).mpr ⟨h.symm,heS⟩,hXnotQ heX⟩)
    have hef : e ≠ f := fun h => het (h ▸ (G.mem_neighborFinset ..).mp (hfA ht))
    have hHpos : 0 < (G.neighborFinset e \ W).card := by
      by_contra! he
      have heSub : G.neighborFinset e ⊆ W := sdiff_eq_empty_iff_subset.mp
        (card_eq_zero.mp (Nat.eq_zero_of_le_zero he))
      have heSmall : G.neighborFinset e ⊆ A.erase t ∪ X.erase e := by
        intro v hv
        have huv := (G.mem_neighborFinset ..).mp hv
        rcases mem_union.mp (heSub hv) with hvQ | hvX
        · rcases mem_insert.mp hvQ with rfl | hvA
          · exact (hXNoa heX huv).elim
          · exact mem_union_left _ (mem_erase.mpr ⟨fun h => het (h ▸ huv), hvA⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨huv.ne.symm,hvX⟩)
      have hc := (card_le_card heSmall).trans (card_union_le _ _)
      rw [G.card_neighborFinset_eq_degree, card_erase_of_mem ht, card_erase_of_mem heX,
        hAcard,hFour] at hc
      have := hd e
      omega
    obtain ⟨heEx, heCov, heCount, heCore⟩ := hextra_cover heP
    have heWK : W ⊆ covered G (insert e D) :=
      heCov ▸ subset_union_left.trans subset_union_right
    have hefD : f ∉ D := by
      have hfS : f ∉ S := fun h => Finset.disjoint_left.mp hSX h hfX
      have hfQ := hXnotQ hfX
      simp only [D,mem_insert,not_or]
      exact ⟨fun h => hfQ (h ▸ hAQ hbA), fun h => hfQ (h ▸ haQ), fun h => hfS (h ▸ hr),
        fun h => hfS (sub_covered G C h)⟩
    have hfDead : f ∈ dead G (insert e D) := by
      have hfN : G.neighborFinset f ⊆ W := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hZero)
      exact dead_of_fresh_subset G (hCD.trans heEx).core_subset (heWK (mem_union_right _ hfX))
        (fun h => (mem_insert.mp h).elim (Ne.symm hef) hefD)
        (sdiff_subset.trans (hfN.trans heWK))
    have hgc := hdeadCount heEx heWK (hAinsert hAD (fun h => hXnotQ heX (hAQ h)))
      (singleton_subset_iff.mpr hfX) (singleton_subset_iff.mpr hfDead)
    rw [card_singleton] at hgc
    exact hn (progress_of_counts G (hCD.trans heEx) (n := 9) (k := 4) (m := 5)
      (by decide) (by omega) heCore (by omega) (by decide))
  have hHone : H.card = 1 := by omega
  obtain ⟨k,hH⟩ := card_eq_one.mp hHone
  obtain ⟨hkfN,hkO⟩ := mem_sdiff.mp (show k ∈ H from hH.symm ▸ mem_singleton_self k)
  have hfk := (G.mem_neighborFinset ..).mp hkfN
  have hkS : k ∉ S := fun h => Finset.disjoint_left.mp (hXneighbors hfX) h hkfN
  have hkCov : k ∈ covered G (insert f D) := hfCov ▸ mem_union_right _ (mem_union_right _
    (hH.symm ▸ mem_singleton_self k))
  by_cases hKF : 3 ≤ (fresh G (insert f D) k).card
  · have hpos : 0 < (fresh G (insert f D) k).card := by omega
    have hEx := (hCD.trans hfEx).step hkCov hpos
    have hExtra := (Expands.refl (G := G) (insert f D)).step hkCov hpos
    have hc := covered_card_expand G hkCov
    have hkC := card_insert_expanded G hpos
    have hdMon := card_le_card hExtra.dead_subset
    exact hn (progress_of_counts G hEx (n := 12) (k := 5) (m := 4)
      (by decide) (by omega) (by omega) (by omega) (by decide))
  have hfdeg : 7 ≤ G.degree f := by
    have hsub : insert k (A ∪ X.erase f) ⊆ G.neighborFinset f := by
      refine insert_subset_iff.mpr ⟨hkfN, union_subset hfA ?_⟩
      intro v hv
      obtain ⟨hfv,hvX⟩ := mem_erase.mp hv
      exact (G.mem_neighborFinset ..).mpr (hXclique hfX hvX hfv.symm)
    have hdisj : Disjoint A (X.erase f) := hXQ.mono hAQ (erase_subset _ _)
    have hkn : k ∉ A ∪ X.erase f := fun h => hkO
      ((union_subset (hAQ.trans subset_union_left) ((erase_subset _ _).trans subset_union_right)) h)
    have h := card_le_card hsub
    rw [card_insert_of_notMem hkn, card_union_of_disjoint hdisj, hAcard,
      card_erase_of_mem hfX,hFour,G.card_neighborFinset_eq_degree] at h
    omega
  have hkNoS : Disjoint S (G.neighborFinset k) := by
    rw [Finset.disjoint_left]
    intro v hvS hvN
    have hkAdj := (G.mem_neighborFinset ..).mp hvN
    have hfZero := (hExtra f (mem_sdiff.mp hfP).1 (fun e => hXnotQ hfX (e ▸ haQ))).1
    have := (distance_two_constraints G hd hn hvS
      ((mem_fresh G).mpr ⟨hkAdj.symm,hkS⟩) hfk.symm hfZero).1
    omega
  have hkNoQ : Disjoint Q (G.neighborFinset k) := by
    rw [Finset.disjoint_left]
    intro v hvQ hvN
    have hkv := (G.mem_neighborFinset ..).mp hvN
    rcases mem_insert.mp hvQ with rfl | hvA
    · have hk := haneighbors ((G.mem_neighborFinset ..).mpr hkv.symm)
      exact (mem_union.mp hk).elim hkS (fun h => hkO (mem_union_left _ h))
    · exact hkO (hAneighbors hvA ((G.mem_neighborFinset ..).mpr hkv.symm))
  have hkX : X ⊆ G.neighborFinset k := by
    intro v hvX
    by_contra hvN
    have hsub : G.neighborFinset k ∩ covered G (insert f D) ⊆ X.erase v := by
      intro w hw
      obtain ⟨hn,hcov⟩ := mem_inter.mp hw
      rw [hfCov,hH] at hcov
      rcases mem_union.mp hcov with hs | hcov
      · exact (Finset.disjoint_left.mp hkNoS hs hn).elim
      rcases mem_union.mp hcov with hW | h
      · rcases mem_union.mp hW with hQ | hX
        · exact (Finset.disjoint_left.mp hkNoQ hQ hn).elim
        · exact mem_erase.mpr ⟨fun e => hvN (e ▸ hn),hX⟩
      · exact (G.notMem_neighborFinset_self k (mem_singleton.mp h ▸ hn)).elim
    have hc := card_le_card hsub
    rw [card_erase_of_mem hvX,hFour] at hc
    have hdₖ := hd k
    have hp := touching_partition G (insert f D) k
    unfold touching at hp
    omega
  let F := X.erase f
  have hFcard : F.card = 3 := by
    change (X.erase f).card = _
    rw [card_erase_of_mem hfX, hFour]
  have hFdead : F ⊆ dead G (insert f D) := by
    intro e he
    obtain ⟨hef,heX⟩ := mem_erase.mp he
    have heS : e ∉ S := fun h => Finset.disjoint_left.mp hSX h heX
    have heQ := hXnotQ heX
    have heD : e ∉ D := by
      simp only [D,mem_insert,not_or]
      exact ⟨fun h => heQ (h ▸ hAQ hbA), fun h => heQ (h ▸ haQ), fun h => heS (h ▸ hr),
        fun h => heS (sub_covered G C h)⟩
    obtain ⟨t,ht,heP⟩ := mem_biUnion.mp heX
    let K := insert t (insert a (insert r C))
    have htCov : covered G K = S ∪ (Q ∪ P t) := hTripleCover ht
    have hcap := (distance_two_triangle G hd hn hr ha ((mem_fresh G).mp ht).1
      (hTriangle t ht).1).2.2.2.2.2 e (mem_sdiff.mp heP).1 (fun h => heQ (h ▸ haQ))
    have hcap' : (fresh G K e).card ≤ 2 := hcap.2
    obtain ⟨q,hq⟩ := card_eq_one.mp (show (X \ P t).card = 1 by
      rw [card_sdiff_of_subset (hPsub ht), hFour, hPcard t ht])
    obtain ⟨hqX,hqP⟩ := mem_sdiff.mp (show q ∈ X \ P t from hq.symm ▸ mem_singleton_self q)
    have hqe : q ∈ fresh G K e := by
      rw [mem_fresh,htCov]
      exact ⟨hXclique heX hqX (fun h => hqP (h ▸ heP)), fun h => (mem_union.mp h).elim
        (fun h => Finset.disjoint_left.mp hSX h hqX)
        (fun h => (mem_union.mp h).elim (hXnotQ hqX) hqP)⟩
    have hke : k ∈ fresh G K e := by
      rw [mem_fresh,htCov]
      refine ⟨((G.mem_neighborFinset ..).mp (hkX heX)).symm,fun h => ?_⟩
      exact (mem_union.mp h).elim hkS
        (fun h => hkO ((union_subset subset_union_left ((hPsub ht).trans subset_union_right)) h))
    have hkq : k ≠ q := fun h => hkO (h ▸ mem_union_right _ hqX)
    have hPair : {k,q} ⊆ fresh G K e := insert_subset_iff.mpr ⟨hke,singleton_subset_iff.mpr hqe⟩
    have heFresh := eq_of_subset_of_card_le hPair (by rw [card_pair hkq]; exact hcap')
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hfAW (mem_union_right _ heX),
      fun h => (mem_insert.mp h).elim hef heD⟩,?_⟩
    intro v hv
    by_cases hvK : v ∈ covered G K
    · rw [htCov] at hvK
      exact (mem_union.mp hvK).elim (fun h => hfEx.cover_subset (hCD.cover_subset h))
        (fun h => hfAW (union_subset subset_union_left ((hPsub ht).trans subset_union_right) h))
    · have hvF : v ∈ fresh G K e := mem_sdiff.mpr ⟨hv,hvK⟩
      rw [← heFresh] at hvF
      exact (insert_subset_iff.mpr ⟨hkCov,singleton_subset_iff.mpr (hfAW (mem_union_right _ hqX))⟩ :
        {k,q} ⊆ covered G (insert f D)) hvF
  have hgc := hdeadCount hfEx hfAW hfAD (erase_subset _ _) hFdead
  rw [hFcard] at hgc
  exact hn (progress_of_counts G (hCD.trans hfEx) (n := 9) (k := 4) (m := 7)
    (by decide) (by omega) hfCore (by omega) (by decide))

end ManyLeaves.Literature.Simarova
