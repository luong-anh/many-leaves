module

public import ManyLeaves.External.GriggsWu.Overlap

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private structure TwoCommon (C D : Finset V) (u x y a b c d : V) : Prop where
  expands : Expands G C D
  budget : credit G C - 3 ≤ credit G D
  cover : covered G D = covered G C ∪ {u, x, y}
  core : u ∈ D
  left : fresh G D x = {a, b, c}
  right : fresh G D y = {d, b, c}
  distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ b ∧ d ≠ c ∧ a ≠ d
  deg_left : G.degree a = 5
  deg_right : G.degree d = 5
  edges : G.Adj a b ∧ G.Adj a c ∧ G.Adj d b ∧ G.Adj d c
  no_old : ∀ w ∈ fresh G D x ∪ fresh G D y, touching G C w = ∅

private theorem TwoCommon.swap {C D : Finset V} {u x y a b c d : V}
    (h : TwoCommon G C D u x y a b c d) : TwoCommon G C D u y x d b c a := by
  obtain ⟨he, hb, hc, hu, hx, hy, ⟨hab, hac, hbc, hdb, hdc, had⟩, ha, hd,
      ⟨hab', hac', hdb', hdc'⟩, ho⟩ := h
  exact ⟨he, hb, by rwa [pair_comm y x], hu, hy, hx,
    ⟨hdb, hdc, hbc, hab, hac, had.symm⟩, hd, ha,
    ⟨hdb', hdc', hab', hac'⟩, by rwa [union_comm]⟩

private theorem TwoCommon.first_split {C D : Finset V} {u x y a b c d : V}
    (h : TwoCommon G C D u x y a b c d) :
    let E := insert x D
    Expands G C E ∧ credit G C - 1 ≤ credit G E ∧
      covered G E = covered G D ∪ {a, b, c} ∧ fresh G E y = {d} ∧
      (fresh G E a).card = 2 ∧ d ∈ fresh G E b ∧ d ∈ fresh G E c := by
  dsimp only
  obtain ⟨hab, hac, hbc, hdb, hdc, had⟩ := h.distinct
  obtain ⟨hab', hac', hdb', hdc'⟩ := h.edges
  have hx : x ∈ covered G D := by simp [h.cover]
  have hy : y ∈ covered G D := by simp [h.cover]
  have ha : a ∈ fresh G D x := by simp [h.left]
  have hb : b ∈ fresh G D x := by simp [h.left]
  have hc : c ∈ fresh G D x := by simp [h.left]
  have hd : d ∈ fresh G D y := by simp [h.right]
  have hp : (fresh G D x).card = 3 := by simp [h.left, hab, hac, hbc]
  have hpos : 0 < (fresh G D x).card := by omega
  have hg := h.expands.step_gain hx hpos
  have hB := h.budget
  have hcov := covered_expand G hx
  rw [h.left] at hcov
  have hdE : d ∉ covered G (insert x D) := by
    simp [hcov, ((mem_fresh G).mp hd).2, hdb, hdc, had.symm]
  have hneighborhood : touching G D a = {x} := by
    ext w
    have ht : touching G D a ⊆ ({x, y} : Finset V) :=
      touching_subset_of_layer G h.cover h.core ((mem_fresh G).mp ha).2
        (h.no_old a (mem_union_left _ ha))
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · rcases mem_insert.mp (ht hw) with rfl | hw'
      · exact mem_singleton_self _
      · obtain rfl := mem_singleton.mp hw'
        have hm := (mem_fresh G).mpr ⟨((mem_touching G).mp hw).1.symm,
          ((mem_fresh G).mp ha).2⟩
        simp [h.right, had, hab, hac] at hm
    · obtain rfl := mem_singleton.mp hw
      exact (mem_touching G).mpr ⟨((mem_fresh G).mp ha).1.symm, hx⟩
  have hta : touching G (insert x D) a = {x, b, c} := by
    ext w
    rw [mem_touching, hcov, mem_union]
    have hm := (mem_touching G (C := D) (u := w) (v := a))
    rw [hneighborhood, mem_singleton] at hm
    have hna : ¬ G.Adj a a := G.irrefl
    simp only [mem_insert, mem_singleton]
    grind
  have hcard : (touching G (insert x D) a).card = 3 := by
    have hxB : x ≠ b := fun he => ((mem_fresh G).mp hb).2 (he ▸ hx)
    have hxC : x ≠ c := fun he => ((mem_fresh G).mp hc).2 (he ▸ hx)
    simp [hta, hxB, hxC, hbc]
  have hfa := touching_partition G (insert x D) a
  have hda := h.deg_left
  refine ⟨h.expands.step hx hpos, by omega, hcov, ?_, by omega, ?_, ?_⟩
  · rw [fresh_expand G hx, h.left, h.right]
    ext w
    simp only [mem_sdiff, mem_insert, mem_singleton]
    grind
  · exact (mem_fresh G).mpr ⟨hdb'.symm, hdE⟩
  · exact (mem_fresh G).mpr ⟨hdc'.symm, hdE⟩

private theorem TwoCommon.child_layer {C D : Finset V} {u x y a b c d g : V}
    (h : TwoCommon G C D u x y a b c d)
    (hn : ¬ Progress G C)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    (hg : g ∈ fresh G (insert x D) a) (hgd : g ≠ d) :
    let E := insert x D
    let P := fresh G E a
    let F := insert a E
    Expands G C F ∧ credit G C - 2 ≤ credit G F ∧
      covered G F = covered G E ∪ P ∧
      touching G F g ⊆ ({a, b, c} ∪ P).erase g := by
  dsimp only
  obtain ⟨he, hb, hcov, _, hp, _, _⟩ := h.first_split

  have ha : a ∈ covered G (insert x D) := by simp [hcov]
  have haC : a ∉ covered G C := fun haC =>
    ((mem_fresh G).mp (show a ∈ fresh G D x by simp [h.left])).2 (h.expands.cover_subset haC)
  have hgD : g ∉ covered G D := fun hgD => ((mem_fresh G).mp hg).2 (by simp [hcov, hgD])
  have hpos : 0 < (fresh G (insert x D) a).card := by omega
  have hB := he.step_gain ha hpos
  have ht := no_old_contacts_of_split G hn he hs hm haC ha hg (by omega)
  have hcov' := covered_expand G ha
  refine ⟨he.step ha hpos, by omega, hcov', ?_⟩
  intro w hw
  obtain ⟨hgw, hwF⟩ := (mem_touching G).mp hw
  rw [hcov', hcov, h.cover] at hwF
  have hwold : w ∉ covered G C := by
    intro hwC
    have := (mem_touching G).mpr ⟨hgw, hwC⟩
    simp [ht] at this
  have hgu : ¬ G.Adj g u := fun ha =>
    hgD ((mem_covered G).mpr (.inr ⟨u, h.core, ha.symm⟩))
  have hgx : ¬ G.Adj g x := by
    intro ha
    have : g ∈ fresh G D x := (mem_fresh G).mpr ⟨ha.symm, hgD⟩
    exact ((mem_fresh G).mp hg).2 (expand_cover_fresh G (by simp [h.cover]) this)
  have hgy : ¬ G.Adj g y := by
    intro ha
    have : g ∈ fresh G D y := (mem_fresh G).mpr ⟨ha.symm, hgD⟩
    rw [h.right] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact hgd rfl
    · exact ((mem_fresh G).mp hg).2 (by simp [hcov])
    · exact ((mem_fresh G).mp hg).2 (by simp [hcov])
  refine mem_erase.mpr ⟨hgw.ne.symm, ?_⟩
  simp only [mem_union, mem_insert, mem_singleton] at hwF ⊢
  grind

private theorem TwoCommon.pair_supported {C D : Finset V} {u x y a b c d : V}
    (h : TwoCommon G C D u x y a b c d)
    (hd : ∀ w, 5 ≤ G.degree w) (hn : ¬ Progress G C)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    (had : ¬ G.Adj a d) :
    let E := insert x D
    fresh G E a ⊆ (fresh G E b ∪ fresh G E c).erase d := by
  intro E g hg
  have hgd : g ≠ d := fun he => had (he ▸ ((mem_fresh G).mp hg).1)
  obtain ⟨he, hb, hc, ht⟩ := TwoCommon.child_layer G h hn hs hm hg hgd

  have hgF : g ∈ covered G (insert a E) := by rw [hc]; exact mem_union_right _ hg
  have hsmall := fresh_le_two_of_no_progress G hn he hb hgF
  change (fresh G (insert a E) g).card ≤ 2 at hsmall
  have hdegree := hd g
  have hpart := touching_partition G (insert a E) g
  have htouch : ∃ w ∈ ({b, c} : Finset V), G.Adj g w := by
    by_contra! hh
    have hsub : touching G (insert a E) g ⊆ insert a ((fresh G E a).erase g) := by
      intro w hw
      obtain ⟨hwg, hw'⟩ := mem_erase.mp (ht hw)
      rcases mem_union.mp hw' with hw' | hw'
      · have hB := fun h => hh w h ((mem_touching G).mp hw).1
        simp only [mem_insert, mem_singleton] at hw' hB
        exact mem_insert.mpr (.inl (by tauto))
      · exact mem_insert_of_mem (mem_erase.mpr ⟨hwg, hw'⟩)
    have hcard := card_le_card hsub
    have hle := card_insert_le a ((fresh G E a).erase g)
    rw [card_erase_of_mem hg] at hle
    obtain ⟨_, _, _, _, hp, _, _⟩ := h.first_split
    change (fresh G E a).card = 2 at hp
    omega
  obtain ⟨w, hw, hgw⟩ := htouch
  have hf := (mem_fresh G).mpr ⟨hgw.symm, ((mem_fresh G).mp hg).2⟩
  refine mem_erase.mpr ⟨hgd, ?_⟩
  rcases mem_insert.mp hw with rfl | hw
  · exact mem_union_left _ hf
  · obtain rfl := mem_singleton.mp hw
    exact mem_union_right _ hf

private theorem TwoCommon.adjacent_progress {C D : Finset V} {u x y a b c d : V}
    (h : TwoCommon G C D u x y a b c d)
    (hd : ∀ w, 5 ≤ G.degree w) (hn : ¬ Progress G C)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    (had : G.Adj a d) : Progress G C := by
  let E := insert x D
  let F := insert a E
  obtain ⟨he, hb, hcov, hy, hp, hdb, hdc⟩ := h.first_split
  have ha : a ∈ covered G E := by simp [E, hcov]
  have hbE : b ∈ covered G E := by simp [E, hcov]
  have hcE : c ∈ covered G E := by simp [E, hcov]
  have hyE : y ∈ covered G E := by simp [E, hcov, h.cover]
  have hdE := ((mem_fresh G).mp hdb).2
  have hdP : d ∈ fresh G E a := (mem_fresh G).mpr ⟨had, hdE⟩
  change (fresh G E a).card = 2 at hp
  have hrem : ((fresh G E a).erase d).card = 1 := by rw [card_erase_of_mem hdP, hp]
  obtain ⟨g, hg'⟩ := card_eq_one.mp hrem
  have hgP : g ∈ fresh G E a := mem_of_mem_erase (by rw [hg']; exact mem_singleton_self _)
  have hgd : g ≠ d := (mem_erase.mp (show g ∈ (fresh G E a).erase d by simp [hg'])).1
  have hP : fresh G E a = {d, g} := by rw [← insert_erase hdP, hg']
  obtain ⟨heF, hbF, hcovF, ht⟩ := TwoCommon.child_layer G h hn hs hm hgP hgd
  change Expands G C F at heF
  change credit G C - 2 ≤ credit G F at hbF
  change covered G F = covered G E ∪ fresh G E a at hcovF
  change touching G F g ⊆ ({a, b, c} ∪ fresh G E a).erase g at ht
  have hgE := ((mem_fresh G).mp hgP).2
  have hgF : g ∈ covered G F := by simp [hcovF, hgP]
  have hdF : d ∈ covered G F := by simp [hcovF, hdP]
  have hf : ∃ w ∈ ({b, c, d} : Finset V), G.Adj g w := by
    by_contra! havoid
    have hsub : touching G F g ⊆ {a} := by
      intro w hw
      have hh := mem_erase.mp (ht hw)
      have ha := ((mem_touching G).mp hw).1
      rw [hP] at hh
      have hw' := fun hm => havoid w hm ha
      simp only [mem_union, mem_insert, mem_singleton] at hh hw' ⊢
      tauto
    have hlt := fresh_le_two_of_no_progress G hn heF hbF hgF
    have hsize := card_le_card hsub
    rw [card_singleton] at hsize
    have hpart := touching_partition G F g
    have hlow := hd g
    omega
  have hya : y ≠ a := fun e => ((mem_fresh G).mp (show a ∈ fresh G D x by simp [h.left])).2
    (e ▸ (by simp [h.cover] : y ∈ covered G D))
  have hyd : d ∈ fresh G E y := hy.symm ▸ mem_singleton_self _
  have hyLive : (fresh G E y).Nonempty := ⟨d, hyd⟩
  have hyF : y ∈ covered G F := by simp [hcovF, hyE]
  have hySub : fresh G E y ⊆ covered G F := by
    change fresh G (insert x D) y ⊆ covered G F
    rw [hy]
    exact singleton_subset_iff.mpr hdF
  have hyDead : y ∈ dead G F := dead_of_split G hyF hya hyLive hySub
  obtain ⟨w, hw, hgw⟩ := hf
  have hfinish {w : V} (hwF : w ∈ covered G F) (hwa : w ≠ a) (hwy : w ≠ y)
      (hf : (fresh G E w).Nonempty) (hsub : fresh G E w ⊆ covered G F) : Progress G C :=
    two_split_progress_of_two_deaths G he hb ha hp hyDead
      (dead_of_split G hwF hwa hf hsub) hyLive hf hwy.symm
  have shared (w : V) (hw : w ∈ covered G E) (hwd : d ∈ fresh G E w)
      (hwg : G.Adj g w) (hwn : w ≠ a) (hwy : w ≠ y) : Progress G C := by
    have hcard := fresh_le_two_of_no_progress G hn he (by omega) hw
    have hsub : ({d, g} : Finset V) ⊆ fresh G E w := by
      simp [insert_subset_iff, hwd, mem_fresh, hwg.symm, hgE]
    have heq := eq_of_subset_of_card_le hsub (by rw [card_pair_eq_two_iff.mpr hgd.symm]; omega)
    exact hfinish (by simp [hcovF, hw]) hwn hwy ⟨d, hwd⟩
      (by rw [← heq]; simp [insert_subset_iff, hdF, hgF])
  have hyD : y ∈ covered G D := by simp [h.cover]
  have hby : b ≠ y := fun e => ((mem_fresh G).mp (show b ∈ fresh G D x by simp [h.left])).2 (e ▸ hyD)
  have hcy : c ≠ y := fun e => ((mem_fresh G).mp (show c ∈ fresh G D x by simp [h.left])).2 (e ▸ hyD)
  obtain ⟨hab, hac, hbc, hdb', hdc', had'⟩ := h.distinct
  rcases mem_insert.mp hw with hwb | hw
  · subst w
    exact shared b hbE hdb hgw hab.symm hby
  rcases mem_insert.mp hw with hwc | hw
  · subst w
    exact shared c hcE hdc hgw hac.symm hcy
  obtain rfl := mem_singleton.mp hw
  have hdy := ((mem_fresh G).mp (show w ∈ fresh G D y by simp [h.right])).1
  have hwy := hdy.ne.symm
  have hga : g ≠ a := ((mem_fresh G).mp hgP).1.ne.symm
  have hgb : g ≠ b := fun e => hgE (e ▸ hbE)
  have hgc : g ≠ c := fun e => hgE (e ▸ hcE)
  have hgy : g ≠ y := fun e => hgE (e ▸ hyE)
  have hsub : ({g, a, b, c, y} : Finset V) ⊆ touching G F w := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_touching]
    exact ⟨⟨hgw.symm, hgF⟩, ⟨had.symm, by simp [hcovF, ha]⟩,
      ⟨h.edges.2.2.1, by simp [hcovF, hbE]⟩, ⟨h.edges.2.2.2, by simp [hcovF, hcE]⟩,
      hdy.symm, by simp [hcovF, hyE]⟩
  have hsize := card_le_card hsub
  have hcards : ({g, a, b, c, y} : Finset V).card = 5 := by
    simp [hga, hgb, hgc, hgy, hab, hac, hya.symm, hbc, hby, hcy]
  rw [hcards] at hsize
  have hpart := touching_partition G F w
  have hdeg := h.deg_right
  have hdzero : (fresh G F w).card = 0 := by omega
  have hdnone := card_eq_zero.mp hdzero
  have hf : (fresh G E w).Nonempty := ⟨g, (mem_fresh G).mpr ⟨hgw.symm, hgE⟩⟩
  exact hfinish hdF had'.symm hwy hf (by
    intro z hz
    by_contra hzc
    have hzf := (mem_fresh G).mpr ⟨((mem_fresh G).mp hz).1, hzc⟩
    simp [hdnone] at hzf)

private theorem TwoCommon.noncross_progress {C D : Finset V} {u x y a b c d : V}
    (h : TwoCommon G C D u x y a b c d)
    (hd : ∀ w, 5 ≤ G.degree w) (hn : ¬ Progress G C)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    (had : ¬ G.Adj a d) : Progress G C := by
  let E := insert x D
  let E' := insert y D
  let P := fresh G E a
  let Q := fresh G E' d
  let F := insert a E
  let B := (fresh G E b).erase d
  let K := (fresh G E c).erase d
  obtain ⟨he, hb, hcov, hy, hp, hdb, hdc⟩ := h.first_split
  obtain ⟨_, _, hcov', _, hq, _, _⟩ := h.swap.first_split
  change covered G E = covered G D ∪ {a, b, c} at hcov
  change covered G E' = covered G D ∪ {d, b, c} at hcov'
  change P.card = 2 at hp
  change Q.card = 2 at hq
  have haE : a ∈ covered G E := by simp [hcov]
  have hbE : b ∈ covered G E := by simp [hcov]
  have hcE : c ∈ covered G E := by simp [hcov]
  have hyD : y ∈ covered G D := by simp [h.cover]
  have hyE : y ∈ covered G E := by simp [hcov, hyD]
  have hB : B.card ≤ 1 := by
    have hle := fresh_le_two_of_no_progress G hn he (by omega) hbE
    rw [card_erase_of_mem hdb]
    omega
  have hK : K.card ≤ 1 := by
    have hle := fresh_le_two_of_no_progress G hn he (by omega) hcE
    rw [card_erase_of_mem hdc]
    omega
  have hU : (B ∪ K).card ≤ 2 := by
    have := card_union_le B K
    omega
  have hI : P = B ∪ K := eq_of_subset_of_card_le (by
    have ht := TwoCommon.pair_supported G h hd hn hs hm had
    intro g hg
    obtain ⟨hgd, hg⟩ := mem_erase.mp (ht hg)
    exact (mem_union.mp hg).elim
      (fun hm => mem_union_left _ (mem_erase.mpr ⟨hgd, hm⟩))
      (fun hm => mem_union_right _ (mem_erase.mpr ⟨hgd, hm⟩))) (by omega)
  have hPQ : Q = P := by
    have ht := TwoCommon.pair_supported G h.swap hd hn hs hm (fun h => had h.symm)
    refine eq_of_subset_of_card_le (fun g hg => ?_) (by omega)
    obtain ⟨hga, hgs⟩ := mem_erase.mp (ht hg)
    have hgE' := ((mem_fresh G).mp hg).2
    have hgE : g ∉ covered G E := by
      rw [hcov]
      intro h'
      apply hgE'
      rw [hcov']
      simp only [mem_union, mem_insert, mem_singleton] at h' ⊢
      tauto
    have hgd : g ≠ d := ((mem_fresh G).mp hg).1.ne.symm
    rw [hI]
    rcases mem_union.mp hgs with hgb | hgc
    · exact mem_union_left _ (mem_erase.mpr ⟨hgd, (mem_fresh G).mpr
        ⟨((mem_fresh G).mp hgb).1, hgE⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hgd, (mem_fresh G).mpr
        ⟨((mem_fresh G).mp hgc).1, hgE⟩⟩)
  obtain ⟨g, hg⟩ := card_pos.mp (by omega : 0 < P.card)
  have hgd : g ≠ d := fun e => had (e ▸ ((mem_fresh G).mp hg).1)
  obtain ⟨heF, hbF, hcovF, ht⟩ := TwoCommon.child_layer G h hn hs hm hg hgd
  change Expands G C F at heF
  change credit G C - 2 ≤ credit G F at hbF
  change covered G F = covered G E ∪ P at hcovF
  change touching G F g ⊆ ({a, b, c} ∪ P).erase g at ht
  have hgF : g ∈ covered G F := by simp [hcovF, hg]
  have hdF : d ∉ covered G F := by
    simp only [hcovF, mem_union, not_or]
    exact ⟨((mem_fresh G).mp hdb).2, fun h => had ((mem_fresh G).mp h).1⟩
  have hgdF : d ∈ fresh G F g :=
    (mem_fresh G).mpr ⟨((mem_fresh G).mp (hPQ.symm ▸ hg)).1.symm, hdF⟩
  have hav : ¬ (G.Adj g b ∧ G.Adj g c) := by
    rintro ⟨hgb, hgc⟩
    have hgE := ((mem_fresh G).mp hg).2
    have hgB : g ∈ B := mem_erase.mpr ⟨hgd, (mem_fresh G).mpr ⟨hgb.symm, hgE⟩⟩
    have hgK : g ∈ K := mem_erase.mpr ⟨hgd, (mem_fresh G).mpr ⟨hgc.symm, hgE⟩⟩
    have hBE : B = {g} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hgB)
      (by rwa [card_singleton])).symm
    have hKE : K = {g} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hgK)
      (by rwa [card_singleton])).symm
    simp [hI, hBE, hKE] at hp
  have hTouchBound (p q : V) (hne : ¬ G.Adj g q)
      (heq : ({a, b, c} : Finset V) = {a, p, q}) : (touching G F g).card ≤ 3 := by
    have hsub : touching G F g ⊆ insert a (insert p (P.erase g)) := by
      intro w hw
      obtain ⟨hwg, hwloc⟩ := mem_erase.mp (ht hw)
      have hgw := ((mem_touching G).mp hw).1
      rw [heq] at hwloc
      simp only [mem_union, mem_insert, mem_singleton, mem_erase] at hwloc ⊢
      grind
    have hle := card_le_card hsub
    have ha := card_insert_le a (insert p (P.erase g))
    have hb := card_insert_le p (P.erase g)
    rw [card_erase_of_mem hg, hp] at hb
    omega
  have ht3 : (touching G F g).card ≤ 3 := by
    by_cases hgb : G.Adj g b
    · exact hTouchBound b c (fun hgc => hav ⟨hgb, hgc⟩) rfl
    · exact hTouchBound c b hgb (by rw [pair_comm c b])
  have hpart := touching_partition G F g
  have hdeg := hd g
  have hfg : 2 ≤ (fresh G F g).card := by omega
  have hpos : 0 < (fresh G F g).card := by omega
  let J := insert g F
  have heJ := heF.step hgF hpos
  have hdJ : d ∈ covered G J := expand_cover_fresh G hgF hgdF
  have shared (w : V) (hw : w ∈ covered G E) (hwd : d ∈ fresh G E w)
      (hsub : fresh G E w ⊆ insert d P) : w ∈ dead G J := by
    have hwF : w ∈ covered G F := by simp [hcovF, hw]
    have hwJ : w ∈ covered G J := covered_mono G (subset_insert ..) hwF
    have hlive : d ∈ fresh G F w := (mem_fresh G).mpr ⟨((mem_fresh G).mp hwd).1, hdF⟩
    have hwg : w ≠ g := fun e => ((mem_fresh G).mp hg).2 (e ▸ hw)
    apply dead_of_split G hwJ hwg ⟨d, hlive⟩
    intro z hz
    have hzin := hsub ((mem_fresh G).mpr ⟨((mem_fresh G).mp hz).1,
      fun he => ((mem_fresh G).mp hz).2 (by simp [hcovF, he])⟩)
    rcases mem_insert.mp hzin with rfl | hP
    · exact hdJ
    · exact covered_mono G (subset_insert ..) (by simp [hcovF, hP])
  have hbSub : fresh G E b ⊆ insert d P := by
    rw [← insert_erase hdb]
    exact insert_subset_insert d (show B ⊆ P by rw [hI]; exact subset_union_left)
  have hcSub : fresh G E c ⊆ insert d P := by
    rw [← insert_erase hdc]
    exact insert_subset_insert d (show K ⊆ P by rw [hI]; exact subset_union_right)
  have hySub : fresh G E y ⊆ insert d P := by
    change fresh G (insert x D) y ⊆ insert d P
    rw [hy]
    exact singleton_subset_iff.mpr (mem_insert_self ..)
  have hyF' : d ∈ fresh G E y := hy.symm ▸ mem_singleton_self _
  have hdJ' : ({b, c, y} : Finset V) ⊆ dead G J := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨shared b hbE hdb hbSub, shared c hcE hdc hcSub, shared y hyE hyF' hySub⟩
  have hdisj := disjoint_dead_of_live G (D := F) (K := {b, c, y}) (by
    intro v hv
    have hvd : d ∈ fresh G E v := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hdb
      · exact hdc
      · exact hyF'
    exact ⟨d, (mem_fresh G).mpr ⟨((mem_fresh G).mp hvd).1, hdF⟩⟩)
  have hgain := split_gain_of_deaths G hgF hpos hdJ' hdisj
  have hby : b ≠ y := fun e => ((mem_fresh G).mp (show b ∈ fresh G D x by simp [h.left])).2 (e ▸ hyD)
  have hcy : c ≠ y := fun e => ((mem_fresh G).mp (show c ∈ fresh G D x by simp [h.left])).2 (e ▸ hyD)
  have hcard : ({b, c, y} : Finset V).card = 3 := by simp [h.distinct.2.2.1, hby, hcy]
  rw [hcard] at hgain
  have hj := card_insert_expanded G hpos
  have hcF := card_le_card heF.core_subset
  exact heJ.progress (by omega) (by omega)

/-- Griggs–Wu, Lemma 3, case 3. The two shared children can each have
at most one fresh neighbor besides the opposite exclusive child.
Counting these contacts forces equality of the next pairs in the
nonadjacent case, allowing the final expansion to kill three leaves. -/
theorem two_common_progress {C : Finset V} {u : V}
    (hd : ∀ w, 5 ≤ G.degree w)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    (hov : ThreeContactOverlap G C u 2) : Progress G C := by
  by_contra hn
  obtain ⟨r, _, x, y, _, _, _, _, _, he, _, hcov, hb, hfx, hfy, hno, hxdeg, hydeg, hi⟩ := hov
  let D := insert u (insert r C)
  let X := fresh G D x
  let Y := fresh G D y
  change X.card = 3 at hfx
  change Y.card = 3 at hfy
  change (X ∩ Y).card = 2 at hi
  obtain ⟨b, c, hbc, hI⟩ := card_eq_two.mp hi
  have hxcard := card_sdiff_add_card_inter X Y
  have hycard := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at hycard
  obtain ⟨a, hA⟩ := card_eq_one.mp (show (X \ Y).card = 1 by omega)
  obtain ⟨d, hB⟩ := card_eq_one.mp (show (Y \ X).card = 1 by omega)
  have ha : a ∈ X \ Y := by rw [hA]; exact mem_singleton_self _
  have hd' : d ∈ Y \ X := by rw [hB]; exact mem_singleton_self _
  have hb' : b ∈ X ∩ Y := by simp [hI]
  have hc' : c ∈ X ∩ Y := by simp [hI]
  have hX : X = {a, b, c} := by
    rw [← sdiff_union_inter X Y, hA, hI, singleton_union]
  have hY : Y = {d, b, c} := by
    rw [← sdiff_union_inter Y X, inter_comm Y X, hB, hI, singleton_union]
  have hab : a ≠ b := fun e => (mem_sdiff.mp ha).2 (e ▸ (mem_inter.mp hb').2)
  have hac : a ≠ c := fun e => (mem_sdiff.mp ha).2 (e ▸ (mem_inter.mp hc').2)
  have hdb : d ≠ b := fun e => (mem_sdiff.mp hd').2 (e ▸ (mem_inter.mp hb').1)
  have hdc : d ≠ c := fun e => (mem_sdiff.mp hd').2 (e ▸ (mem_inter.mp hc').1)
  have had : a ≠ d := fun e => (mem_sdiff.mp ha).2 (e ▸ (mem_sdiff.mp hd').1)
  obtain ⟨_, ha5, haAdj⟩ := hxdeg a (mem_sdiff.mp ha).1
  obtain ⟨_, hd5, hdAdj⟩ := hydeg d (mem_sdiff.mp hd').1
  have h : TwoCommon G C D u x y a b c d := ⟨he, hb, hcov, mem_insert_self .., hX, hY,
    ⟨hab, hac, hbc, hdb, hdc, had⟩, ha5 (mem_sdiff.mp ha).2, hd5 (mem_sdiff.mp hd').2,
    ⟨haAdj (.inl (mem_sdiff.mp ha).2) b (mem_inter.mp hb').1 hab.symm,
     haAdj (.inl (mem_sdiff.mp ha).2) c (mem_inter.mp hc').1 hac.symm,
     hdAdj (.inl (mem_sdiff.mp hd').2) b (mem_inter.mp hb').2 hdb.symm,
     hdAdj (.inl (mem_sdiff.mp hd').2) c (mem_inter.mp hc').2 hdc.symm⟩, hno⟩
  by_cases hEdge : G.Adj a d
  · exact hn (TwoCommon.adjacent_progress G h hd hn hs hm hEdge)
  · exact hn (TwoCommon.noncross_progress G h hd hn hs hm hEdge)

end ManyLeaves.Literature.GriggsWu
