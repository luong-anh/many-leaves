module

public import ManyLeaves.External.Simarova.Expansion

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (Expands touching mem_touching touching_partition mem_fresh
  card_insert_expanded dead_of_fresh_subset)

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A neighbor without contacts to the covered set lies outside it when
the vertex it meets is outside. -/
theorem no_contact_outside {C : Finset V} {a b : V}
    (ha : a ∉ covered G C) (hab : G.Adj a b) (hb : (touching G C b).card = 0) :
    b ∉ covered G C := by
  intro h
  rcases (mem_covered G).mp h with h | ⟨v,hv,hvb⟩
  · exact ha ((mem_covered G).mpr (.inr ⟨b,h,hab.symm⟩))
  · have hmem := (mem_touching G).mpr ⟨hvb.symm,sub_covered G C hv⟩
    exact notMem_empty v (card_eq_zero.mp hb ▸ hmem)

/-- Sections 3.1–3.2.1 and the degree cap in Lemma 2.
If there is no potential-preserving expansion along `r, a, b`, where `b`
has no covered neighbors, then `b` has degree six. Every outside neighbor
of `a` or `r` belongs to the closed neighborhood of `b`. -/
theorem distance_two_constraints {C : Finset V} (hd : ∀ v, 6 ≤ G.degree v)
    (hn : ¬ Progress G C) {r a b : V} (hr : r ∈ covered G C)
    (ha : a ∈ fresh G C r) (hab : G.Adj a b) (hb : (touching G C b).card = 0) :
    let E := insert b (insert a (insert r C))
    let U := insert b (fresh G C b)
    G.degree b = 6 ∧ Expands G C E ∧ E.card ≤ C.card + 3 ∧
      covered G E = covered G C ∪ U ∧
      fresh G C r ∪ fresh G C a ⊆ U := by
  have hno (w : V) (hw : w ∈ covered G C) : ¬ G.Adj b w := by
    intro h
    exact notMem_empty w (card_eq_zero.mp hb ▸ (mem_touching G).mpr ⟨h,hw⟩)
  have hbFresh := (mem_fresh G).mpr ⟨hab,no_contact_outside G ((mem_fresh G).mp ha).2 hab hb⟩
  have hbr : b ∉ fresh G C r := fun h => hno r hr ((mem_fresh G).mp h).1.symm
  have hra := card_pos.mpr ⟨a,ha⟩
  have haC : a ∈ covered G (insert r C) := GriggsWu.expand_cover_fresh G hr ha
  have hab' : b ∈ fresh G (insert r C) a := by
    rw [GriggsWu.fresh_expand G hr]
    exact mem_sdiff.mpr ⟨hbFresh,hbr⟩
  have hp := card_pos.mpr ⟨b,hab'⟩
  let D := insert a (insert r C)
  let N := fresh G C r ∪ fresh G C a
  have hD : covered G D = covered G C ∪ N := outside_star_cover G hr ha
  have hbD : b ∈ covered G D := by rw [hD]; exact mem_union_right _ (mem_union_right _ hbFresh)
  have hr_le : (fresh G C r).card ≤ 2 := by
    by_contra! h
    exact hn (three_children G hr h)
  have ha_le : (fresh G C a).card ≤ 3 :=
    outside_degree_le_three G hd hn ((mem_fresh G).mp ha).2
      (card_pos.mpr ⟨r,(mem_touching G).mpr ⟨((mem_fresh G).mp ha).1.symm,hr⟩⟩)
  have hN : N.card ≤ 5 := (card_union_le _ _).trans (by omega)
  have hbd := hd b
  have hbp := touching_partition G C b
  have hremaining : fresh G D b = fresh G C b \ N := by
    ext v
    rw [mem_fresh, hD, mem_sdiff, mem_fresh, mem_union]
    tauto
  have hbpos : 0 < (fresh G D b).card := by
    rw [hremaining]
    have hi := card_le_card (inter_subset_right (s₁ := fresh G C b) (s₂ := N))
    have hpart := card_sdiff_add_card_inter (fresh G C b) N
    omega
  let E := insert b D
  have hex : Expands G C E := (((Expands.refl C).step hr hra).step haC hp).step hbD hbpos
  have hE : covered G E = covered G C ∪ (N ∪ fresh G C b) := by
    rw [covered_expand G hbD, hD, union_assoc, hremaining, union_sdiff_self_eq_union]
  have hcards : (covered G E).card = (covered G C).card + (N ∪ fresh G C b).card := by
    rw [hE, card_union_of_disjoint]
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨disjoint_sdiff_self_right,disjoint_sdiff_self_right⟩,disjoint_sdiff_self_right⟩
  have hcore : E.card ≤ C.card + 3 := by
    change (insert b (insert a (insert r C))).card ≤ _
    rw [card_insert_expanded G hbpos,card_insert_expanded G hp,card_insert_expanded G hra]
  have hcap : (N ∪ fresh G C b).card ≤ 7 := by
    by_contra! h
    exact hn (progress_of_counts G hex (n := 8) (k := 3) (m := 0) (by decide)
      (by omega) hcore (by simpa using card_le_card hex.dead_subset) (by decide))
  have hsubset : insert b (fresh G C b) ⊆ N ∪ fresh G C b :=
    insert_subset_iff.mpr ⟨mem_union_left _ (mem_union_right _ hbFresh),subset_union_right⟩
  have hcard : (insert b (fresh G C b)).card = (fresh G C b).card + 1 :=
    card_insert_of_notMem fun h => ((mem_fresh G).mp h).1.ne rfl
  have hle := card_le_card hsubset
  have heq := eq_of_subset_of_card_le hsubset (by omega)
  exact ⟨by omega, hex, hcore, hE.trans (congrArg _ heq.symm), heq ▸ subset_union_left⟩

/-- Sections 3.1–3.3 and Lemmas 1–4. A stalled configuration at distance two
has a boundary vertex with three old contacts and a triangle of outside neighbors.
Each vertex of the triangle has degree six and no old contacts. Other neighbors
of the second vertex have no old contacts and at most two neighbors left
after the three-vertex expansion. -/
theorem distance_two_triangle {C : Finset V} (hd : ∀ v, 6 ≤ G.degree v)
    (hn : ¬ Progress G C) {r a b : V} (hr : r ∈ covered G C)
    (ha : a ∈ fresh G C r) (hab : G.Adj a b) (hb : (touching G C b).card = 0) :
    (touching G C a).card = 3 ∧ (fresh G C a).card = 3 ∧
      (∀ w ∈ touching G C a, fresh G C w = {a}) ∧
      (∀ v ∈ fresh G C a, (touching G C v).card = 0 ∧ G.degree v = 6) ∧
      (fresh G C a : Set V).Pairwise G.Adj ∧
      ∀ v ∈ fresh G C b, v ≠ a → (touching G C v).card = 0 ∧
        (fresh G (insert b (insert a (insert r C))) v).card ≤ 2 := by
  obtain ⟨hdb,hex,hcore,hcov,_⟩ := distance_two_constraints G hd hn hr ha hab hb
  let U := insert b (fresh G C b)
  let E := insert b (insert a (insert r C))
  have haC := ((mem_fresh G).mp ha).2
  have hbC := no_contact_outside G haC hab hb
  have haU : a ∈ U := mem_insert_of_mem ((mem_fresh G).mpr ⟨hab.symm,haC⟩)
  have hUout (v : V) (hv : v ∈ U) : v ∉ covered G C := by
    rcases mem_insert.mp hv with rfl | hv
    · exact hbC
    · exact ((mem_fresh G).mp hv).2
  have hUcard : U.card = 7 := by
    have := touching_partition G C b
    have he : b ∉ fresh G C b := fun h => ((mem_fresh G).mp h).1.ne rfl
    change (insert b (fresh G C b)).card = _
    rw [card_insert_of_notMem he]
    omega
  have hnew : (covered G C).card + 7 = (covered G E).card := by
    rw [hcov, card_union_of_disjoint]
    · rw [show (insert b (fresh G C b)).card = 7 from hUcard]
    · exact Finset.disjoint_left.mpr fun v hv hv' => hUout v hv' hv
  have hthree (v : V) (hv : v ∉ covered G C) (ht : 0 < (touching G C v).card) :
      3 ≤ (touching G C v).card := by
    have := outside_degree_le_three G hd hn hv ht
    have := touching_partition G C v
    have := hd v
    omega
  have hlocal (v : V) (hv : v ∈ U) (hvne : v ≠ b) (w : V)
      (hw : w ∈ touching G C v) :
      fresh G C w ∪ fresh G C v ⊆ U := by
    obtain ⟨hvw,hwC⟩ := (mem_touching G).mp hw
    have hbv := ((mem_fresh G).mp ((mem_insert.mp hv).resolve_left hvne)).1
    exact (distance_two_constraints G hd hn hwC ((mem_fresh G).mpr
      ⟨hvw.symm,hUout v hv⟩) hbv.symm hb).2.2.2.2
  let M := U.biUnion (touching G C)
  have hrM : r ∈ M := mem_biUnion.mpr ⟨a,haU,(mem_touching G).mpr
    ⟨((mem_fresh G).mp ha).1.symm,hr⟩⟩
  have hMa : touching G C a ⊆ M := fun _ hw => mem_biUnion.mpr ⟨a,haU,hw⟩
  have hM3 : 3 ≤ M.card :=
    (hthree a haC (card_pos.mpr ⟨r,(mem_touching G).mpr
      ⟨((mem_fresh G).mp ha).1.symm,hr⟩⟩)).trans (card_le_card hMa)
  have hdead : M.erase r ⊆ dead G E := by
    intro w hw
    obtain ⟨hwr,hwM⟩ := mem_erase.mp hw
    obtain ⟨v,hv,hwv⟩ := mem_biUnion.mp hwM
    obtain ⟨hvw,hwC⟩ := (mem_touching G).mp hwv
    have hvne : v ≠ b := by
      intro h
      subst v
      exact notMem_empty w (card_eq_zero.mp hb ▸ hwv)
    have hnot : w ∉ C := GriggsWu.fresh_not_core G
      ((mem_fresh G).mpr ⟨hvw.symm,hUout v hv⟩)
    apply dead_of_fresh_subset G hex.core_subset (hex.cover_subset hwC)
    · simpa only [E,mem_insert,not_or] using
        And.intro (fun e : w = b => hbC (e ▸ hwC))
          (And.intro (fun e : w = a => haC (e ▸ hwC)) (And.intro hwr hnot))
    · rw [hcov]
      exact subset_union_left.trans ((hlocal v hv hvne w hwv).trans subset_union_right)
  have hdisj : Disjoint (dead G C) (M.erase r) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨v,hv,hwv⟩ := mem_biUnion.mp (mem_of_mem_erase hw')
    exact Finset.disjoint_left.mp (GriggsWu.touching_disjoint_dead G (hUout v hv)) hw hwv
  have hMle : M.card ≤ 3 := by
    by_contra! h
    have hgain := hex.dead_count hdead hdisj
    rw [card_erase_of_mem hrM] at hgain
    exact hn (progress_of_counts G hex (n := 7) (k := 3) (m := 3)
      (by decide) hnew.le hcore (by omega) (by decide))
  have huniq (v : V) (hv : v ∈ U) (hne : v ≠ a) : (touching G C v).card = 0 := by
    by_contra h
    have hvne : v ≠ b := fun h' => h (h' ▸ hb)
    obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have hvdead : v ∈ dead G E := by
      have hvE : v ∈ covered G E := by rw [hcov]; exact mem_union_right _ hv
      apply dead_of_fresh_subset G hex.core_subset hvE
      · have hvo := hUout v hv
        simpa [E,hvne,hne,show v ≠ r from fun e => hvo (e ▸ hr)] using
          (fun hc : v ∈ C => hvo (sub_covered G C hc))
      · rw [hcov]
        exact subset_union_right.trans ((hlocal v hv hvne w hw).trans subset_union_right)
    have hvM : v ∉ M := by
      intro hvM
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp hvM
      exact hUout v hv ((mem_touching G).mp hu).2
    have hgain := hex.dead_count (insert_subset_iff.mpr ⟨hvdead,hdead⟩) (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rcases mem_insert.mp hx' with he | hx'
      · rw [he] at hx
        exact hUout v hv (mem_sdiff.mp (mem_filter.mp hx).1).1
      · exact Finset.disjoint_left.mp hdisj hx hx')
    rw [card_insert_of_notMem (fun h => hvM (mem_of_mem_erase h)),card_erase_of_mem hrM] at hgain
    exact hn (progress_of_counts G hex (n := 7) (k := 3) (m := 3)
      (by decide) hnew.le hcore (by omega) (by decide))
  have hrTouch := (mem_touching G).mpr ⟨((mem_fresh G).mp ha).1.symm,hr⟩
  have h3 : (touching G C a).card = 3 := by
    have := card_le_card hMa
    have := hthree a haC (card_pos.mpr ⟨r,hrTouch⟩)
    omega
  have hsub := hlocal a haU hab.ne r hrTouch
  have hzero (v : V) (hv : v ∈ fresh G C a) : (touching G C v).card = 0 :=
    huniq v (hsub (mem_union_right _ hv)) ((mem_fresh G).mp hv).1.ne.symm
  refine ⟨h3,?_,?_,?_,?_,?_⟩
  · have := outside_degree_le_three G hd hn haC (card_pos.mpr ⟨r,hrTouch⟩)
    have := touching_partition G C a
    have := hd a
    omega
  · intro w hw
    obtain ⟨haw,hwC⟩ := (mem_touching G).mp hw
    have ham := (mem_fresh G).mpr ⟨haw.symm,haC⟩
    refine Subset.antisymm (fun v hv => mem_singleton.mpr ?_) (singleton_subset_iff.mpr ham)
    by_contra h
    have hvU := hlocal a haU hab.ne w hw (mem_union_left _ hv)
    have hvT := card_pos.mpr ⟨w,(mem_touching G).mpr ⟨((mem_fresh G).mp hv).1.symm,hwC⟩⟩
    exact (Nat.ne_of_gt hvT) (huniq v hvU h)
  · intro v hv
    exact ⟨hzero v hv,(distance_two_constraints G hd hn hr ha
      ((mem_fresh G).mp hv).1 (hzero v hv)).1⟩
  · intro v hv w hw hne
    have hvw := (distance_two_constraints G hd hn hr ha
      ((mem_fresh G).mp hv).1 (hzero v hv)).2.2.2.2 (mem_union_right _ hw)
    exact ((mem_fresh G).mp ((mem_insert.mp hvw).resolve_left hne.symm)).1
  · intro v hv hva
    have hvU : v ∈ U := mem_insert_of_mem hv
    refine ⟨huniq v hvU hva,?_⟩
    by_contra! h
    change 2 < (fresh G E v).card at h
    change E.card ≤ C.card + 3 at hcore
    have hvE : v ∈ covered G E := by rw [hcov]; exact mem_union_right _ hvU
    have hp : 0 < (fresh G E v).card := by omega
    have hex' : Expands G C (insert v E) := hex.step hvE hp
    have hcov' := covered_card_expand G hvE
    have hcore' := card_insert_expanded G hp
    have hgain := hex.dead_count hdead hdisj
    rw [card_erase_of_mem hrM] at hgain
    change (dead G C).card + (M.card - 1) ≤ (dead G E).card at hgain
    have hdead' := card_le_card ((Expands.refl (G := G) E).step hvE hp).dead_subset
    exact hn (progress_of_counts G hex' (n := 10) (k := 4) (m := 2)
      (by decide) (by omega) (by omega) (by omega) (by decide))

/-- Section 3, Corollary 1. A neighbor of the second vertex, other than the
boundary vertex itself, touches one of the other two vertices of the triangle. -/
theorem distance_two_common_neighbor {C : Finset V} (hd : ∀ v, 6 ≤ G.degree v)
    (hn : ¬ Progress G C) {r a b v : V} (hr : r ∈ covered G C)
    (ha : a ∈ fresh G C r) (hab : G.Adj a b) (hb : (touching G C b).card = 0)
    (hv : v ∈ fresh G C b) (hva : v ≠ a) :
    ∃ w ∈ fresh G C a, w ≠ b ∧ G.Adj v w := by
  obtain ⟨_,h3,_,_,hclique,hother⟩ := distance_two_triangle G hd hn hr ha hab hb
  obtain ⟨hvzero,hmax⟩ := hother v hv hva
  obtain ⟨hdb,_,_,hcov,hsub⟩ := distance_two_constraints G hd hn hr ha hab hb
  have haC := ((mem_fresh G).mp ha).2
  have hbC := no_contact_outside G haC hab hb
  have hbA := (mem_fresh G).mpr ⟨hab,hbC⟩
  let B := (fresh G C a).erase b
  have hB2 : B.card = 2 := by rw [card_erase_of_mem hbA,h3]
  by_cases hvA : v ∈ fresh G C a
  · have hvB : v ∈ B := mem_erase.mpr ⟨((mem_fresh G).mp hv).1.ne.symm,hvA⟩
    obtain ⟨w,hw⟩ := card_pos.mp
      (show 0 < (B.erase v).card by rw [card_erase_of_mem hvB,hB2]; decide)
    obtain ⟨hwv,hwB⟩ := mem_erase.mp hw
    obtain ⟨hwb,hwA⟩ := mem_erase.mp hwB
    exact ⟨w,hwA,hwb,hclique hvA hwA hwv.symm⟩
  by_contra! hnone
  let E := insert b (insert a (insert r C))
  let U := insert b (fresh G C b)
  let Q := insert v (insert a B)
  have hUcard : U.card = 7 := by
    have := touching_partition G C b
    have he : b ∉ fresh G C b := fun h => ((mem_fresh G).mp h).1.ne rfl
    change (insert b (fresh G C b)).card = _
    rw [card_insert_of_notMem he]
    omega
  have hQa : a ∉ B := fun h => ((mem_fresh G).mp (mem_of_mem_erase h)).1.ne rfl
  have hQv : v ∉ insert a B := fun h => (mem_insert.mp h).elim hva
    (fun h => hvA (mem_of_mem_erase h))
  have hQcard : Q.card = 4 := by
    change (insert v (insert a B)).card = _
    rw [card_insert_of_notMem hQv,card_insert_of_notMem hQa,hB2]
  have hQU : Q ⊆ U := by
    refine insert_subset_iff.mpr ⟨mem_insert_of_mem hv,insert_subset_iff.mpr ⟨?_,?_⟩⟩
    · exact mem_insert_of_mem ((mem_fresh G).mpr ⟨hab.symm,haC⟩)
    · exact fun w hw => hsub (mem_union_right _ (mem_of_mem_erase hw))
  have htouch : touching G E v ⊆ U \ Q := by
    intro w hw
    obtain ⟨hvw,hwE⟩ := (mem_touching G).mp hw
    rw [hcov,mem_union] at hwE
    refine mem_sdiff.mpr ⟨hwE.resolve_left (fun hwC => notMem_empty w
      (card_eq_zero.mp hvzero ▸ (mem_touching G).mpr ⟨hvw,hwC⟩)),?_⟩
    intro hwQ
    rcases mem_insert.mp hwQ with rfl | hwQ
    · exact hvw.ne rfl
    rcases mem_insert.mp hwQ with rfl | hwB
    · exact hvA ((mem_fresh G).mpr ⟨hvw.symm,((mem_fresh G).mp hv).2⟩)
    · obtain ⟨hwb,hwA⟩ := mem_erase.mp hwB
      exact hnone w hwA hwb hvw
  have hcount := card_le_card htouch
  rw [card_sdiff_of_subset hQU,hUcard,hQcard] at hcount
  have hpart := touching_partition G E v
  have hdegree := hd v
  change (fresh G E v).card ≤ 2 at hmax
  omega

end ManyLeaves.Literature.Simarova
