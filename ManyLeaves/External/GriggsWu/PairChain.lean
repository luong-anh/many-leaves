module

public import ManyLeaves.External.GriggsWu.Overlap

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest

namespace ManyLeaves.Literature.GriggsWu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The current pair in Griggs–Wu's chain, together with the two vertices
waiting at its opposite end. Outside the original covered set, only the
current pair and the two vertices watching the far pair can still expand. -/
structure PairChain (C E : Finset V) (a b y c d e : V) : Prop where
  expands : Expands G C E
  budget : credit G C - 1 ≤ credit G E
  left_mem : a ∈ covered G E
  right_mem : b ∈ covered G E
  left_new : a ∉ covered G C
  right_new : b ∉ covered G C
  left_card : (fresh G E a).card = 2
  right_card : (fresh G E b).card = 2
  distinct : a ≠ b
  watchers_mem : y ∈ covered G E ∧ c ∈ covered G E
  watchers_distinct : y ≠ c
  apart : a ≠ y ∧ a ≠ c ∧ b ≠ y ∧ b ≠ c
  far_left : fresh G E y = {d, e}
  far_right : fresh G E c = {d, e}
  far_edge : G.Adj d e
  far_degrees : G.degree d = 5 ∧ G.degree e = 5
  frontier : ∀ w ∈ covered G E, w ∉ covered G C → (fresh G E w).Nonempty →
    w ∈ ({a, b, y, c} : Finset V)

namespace PairChain

variable {G} {C E : Finset V} {a b y c d e : V}

theorem swap (h : PairChain G C E a b y c d e) : PairChain G C E b a y c d e :=
  { h with
    left_mem := h.right_mem
    right_mem := h.left_mem
    left_new := h.right_new
    right_new := h.left_new
    left_card := h.right_card
    right_card := h.left_card
    distinct := h.distinct.symm
    apart := ⟨h.apart.2.2.1, h.apart.2.2.2, h.apart.1, h.apart.2.1⟩
    frontier := fun w hw hwC hwL => by
      have := h.frontier w hw hwC hwL
      simp only [mem_insert, mem_singleton] at this ⊢
      tauto }

theorem swap_far (h : PairChain G C E a b y c d e) : PairChain G C E a b y c e d :=
  { h with
    far_left := by rw [pair_comm e d]; exact h.far_left
    far_right := by rw [pair_comm e d]; exact h.far_right
    far_edge := h.far_edge.symm
    far_degrees := h.far_degrees.symm }

private theorem child_contacts (h : PairChain G C E a b y c d e)
    (hn : ¬ Progress G C)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    {g : V} (hg : g ∈ fresh G E a) (hgd : g ≠ d) (hge : g ≠ e) :
    touching G (insert a E) g ⊆ ({a, b} ∪ fresh G E a).erase g := by
  have ht := no_old_contacts_of_split G hn h.expands hs hm h.left_new h.left_mem hg
    (by have := h.budget; rw [h.left_card]; omega)
  have hgE := ((mem_fresh G).mp hg).2
  intro w hw
  obtain ⟨hgw, hwF⟩ := (mem_touching G).mp hw
  rw [covered_expand G h.left_mem, mem_union] at hwF
  refine mem_erase.mpr ⟨hgw.ne.symm, ?_⟩
  rcases hwF with hwE | hwP
  · have hwC : w ∉ covered G C := by
      intro hwC
      have := (mem_touching G).mpr ⟨hgw, hwC⟩
      simp [ht] at this
    have hgm : g ∈ fresh G E w := (mem_fresh G).mpr ⟨hgw.symm, hgE⟩
    have hwS := h.frontier w hwE hwC ⟨g, hgm⟩
    simp only [mem_insert, mem_singleton] at hwS
    rcases hwS with rfl | rfl | rfl | rfl
    · exact mem_union_left _ (mem_insert_self ..)
    · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
    · have := h.far_left ▸ hgm
      simp [hgd, hge] at this
    · have := h.far_right ▸ hgm
      simp [hgd, hge] at this
  · exact mem_union_right _ hwP

/-- Away from the far pair, every new child contacts the other parent and
its sibling. It has exactly two children of its own. -/
private theorem ordinary_child (h : PairChain G C E a b y c d e)
    (hd : ∀ w, 5 ≤ G.degree w) (hn : ¬ Progress G C)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    {g j : V} (hg : g ∈ fresh G E a) (hj : j ∈ fresh G E a)
    (hgj : g ≠ j) (hgd : g ≠ d) (hge : g ≠ e) :
    g ∈ fresh G E b ∧ G.Adj g j ∧ (fresh G (insert a E) g).card = 2 := by
  have hp := card_pos.mpr ⟨g, hg⟩
  have he := h.expands.step h.left_mem hp
  have hgF := expand_cover_fresh G h.left_mem hg
  have hb := h.expands.step_gain h.left_mem hp
  have hs2 := fresh_le_two_of_no_progress G hn he
    (by have := h.budget; rw [h.left_card] at hb; omega) hgF
  have hpart := touching_partition G (insert a E) g
  have hdg := hd g
  have hP : ({g, j} : Finset V) = fresh G E a := eq_of_subset_of_card_le
    (by simp [insert_subset_iff, hg, hj]) (by rw [card_pair_eq_two_iff.mpr hgj, h.left_card])
  have hsub : touching G (insert a E) g ⊆ {a, b, j} := by
    intro w hw
    have ht := mem_erase.mp (h.child_contacts hn hs hm hg hgd hge hw)
    rw [← hP] at ht
    simp only [mem_union, mem_insert, mem_singleton] at ht ⊢
    tauto
  have hcard : ({a, b, j} : Finset V).card = 3 := by
    have hjE := ((mem_fresh G).mp hj).2
    have haj : a ≠ j := fun e => hjE (e ▸ h.left_mem)
    have hbj : b ≠ j := fun e => hjE (e ▸ h.right_mem)
    simp [h.distinct, haj, hbj]
  have hle := card_le_card hsub
  have hEq := eq_of_subset_of_card_le hsub (by omega)
  have hAdj (w : V) (hw : w ∈ ({a, b, j} : Finset V)) : G.Adj g w :=
    ((mem_touching G).mp (hEq.symm ▸ hw)).1
  exact ⟨(mem_fresh G).mpr ⟨(hAdj b (by simp)).symm, ((mem_fresh G).mp hg).2⟩,
    hAdj j (by simp), by omega⟩

/-- Reaching both vertices at the opposite end kills both watchers. -/
private theorem close_both (h : PairChain G C E a b y c d e)
    (hd : d ∈ fresh G E a) (he : e ∈ fresh G E a) : Progress G C := by
  have hf : (fresh G E y).Nonempty := ⟨d, h.far_left.symm ▸ mem_insert_self ..⟩
  have hf' : (fresh G E c).Nonempty := ⟨d, h.far_right.symm ▸ mem_insert_self ..⟩
  have hsub : ({d, e} : Finset V) ⊆ covered G (insert a E) := by
    simp [insert_subset_iff, expand_cover_fresh G h.left_mem hd, expand_cover_fresh G h.left_mem he]
  have hy := dead_of_split G (covered_mono G (subset_insert ..) h.watchers_mem.1)
    h.apart.1.symm hf (h.far_left.symm ▸ hsub)
  have hc := dead_of_split G (covered_mono G (subset_insert ..) h.watchers_mem.2)
    h.apart.2.1.symm hf' (h.far_right.symm ▸ hsub)
  exact two_split_progress_of_two_deaths G h.expands h.budget h.left_mem h.left_card
    hy hc hf hf' h.watchers_distinct

private theorem close_one (h : PairChain G C E a b y c d e)
    (hd : ∀ w, 5 ≤ G.degree w) (hn : ¬ Progress G C)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    (he : e ∈ fresh G E a) (hnd : d ∉ fresh G E a) : Progress G C := by
  let F := insert a E
  have hde := h.far_edge.ne
  have hdY : d ∈ fresh G E y := h.far_left.symm ▸ mem_insert_self ..
  have heY : e ∈ fresh G E y := h.far_left.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have heC : e ∈ fresh G E c := h.far_right.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hdE := ((mem_fresh G).mp hdY).2
  have heE := ((mem_fresh G).mp heY).2
  have hrem : ((fresh G E a).erase e).card = 1 := by rw [card_erase_of_mem he, h.left_card]
  obtain ⟨g, hg'⟩ := card_eq_one.mp hrem
  have hgM : g ∈ (fresh G E a).erase e := hg'.symm ▸ mem_singleton_self _
  obtain ⟨hge, hg⟩ := mem_erase.mp hgM
  have hgd : g ≠ d := fun h => hnd (h ▸ hg)
  have hgE := ((mem_fresh G).mp hg).2
  have hP : fresh G E a = {e, g} := by rw [← insert_erase he, hg']
  obtain ⟨hgb, hge', hfg⟩ := h.ordinary_child hd hn hs hm hg he hge hgd hge
  have hNeighbor : G.neighborFinset e = {y, c, d, a, g} := by
    have hsub : ({y, c, d, a, g} : Finset V) ⊆ G.neighborFinset e := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_neighborFinset]
      exact ⟨((mem_fresh G).mp heY).1.symm, ((mem_fresh G).mp heC).1.symm,
        h.far_edge.symm, ((mem_fresh G).mp he).1.symm, hge'.symm⟩
    have hdy : d ≠ y := fun e => hdE (e.symm ▸ h.watchers_mem.1)
    have hdc : d ≠ c := fun e => hdE (e.symm ▸ h.watchers_mem.2)
    have hda : d ≠ a := fun e => hdE (e.symm ▸ h.left_mem)
    have hgy : g ≠ y := fun e => hgE (e.symm ▸ h.watchers_mem.1)
    have hgc : g ≠ c := fun e => hgE (e.symm ▸ h.watchers_mem.2)
    have hga : g ≠ a := fun e => hgE (e.symm ▸ h.left_mem)
    have hcard : ({y, c, d, a, g} : Finset V).card = 5 := by
      simp [h.watchers_distinct, hdy.symm, hdc.symm, h.apart.1.symm, h.apart.2.1.symm,
        hgy.symm, hgc.symm, hgd.symm, hda, hga.symm]
    exact (eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, h.far_degrees.2, hcard])).symm
  have heb : e ∉ fresh G E b := by
    intro hf
    have hb : b ∈ G.neighborFinset e := (mem_neighborFinset G _ _).mpr ((mem_fresh G).mp hf).1.symm
    rw [hNeighbor] at hb
    have hbd : b ≠ d := fun e => hdE (e ▸ h.right_mem)
    have hbg : b ≠ g := fun e => hgE (e ▸ h.right_mem)
    simp [h.apart.2.2.1, h.apart.2.2.2, hbd, h.distinct.symm, hbg] at hb
  have hdb : d ∈ fresh G E b := by
    have hrem : ((fresh G E b).erase g).card = 1 := by rw [card_erase_of_mem hgb, h.right_card]
    obtain ⟨j, hj⟩ := card_eq_one.mp hrem
    obtain ⟨hjg, hjB⟩ := mem_erase.mp (hj.symm ▸ mem_singleton_self j)
    have hje : j ≠ e := fun h => heb (h ▸ hjB)
    by_cases hjd : j = d
    · exact hjd ▸ hjB
    · have hjA := (h.swap.ordinary_child hd hn hs hm hjB hgb hjg hjd hje).1
      simp [hP, hje, hjg] at hjA
  have hgd' := (h.swap.ordinary_child hd hn hs hm hgb hdb hgd hgd hge).2.1
  have haPos := card_pos.mpr ⟨e, he⟩
  have heF := h.expands.step h.left_mem haPos
  have hgF : g ∈ covered G F := expand_cover_fresh G h.left_mem hg
  have hxF := h.expands.step_gain h.left_mem haPos
  rw [h.left_card] at hxF
  have hB := h.budget
  have hcovF : covered G F = covered G E ∪ {e, g} := by rw [covered_expand G h.left_mem, hP]
  have hdF : d ∉ covered G F := by simp [hcovF, hdE, hde, hgd.symm]
  change (fresh G F g).card = 2 at hfg
  have hfgPos : 0 < (fresh G F g).card := by omega
  let J := insert g F
  have heJ := heF.step hgF hfgPos
  have hdJ : d ∈ covered G J := expand_cover_fresh G hgF ((mem_fresh G).mpr ⟨hgd', hdF⟩)
  have heF' : e ∈ covered G F := by simp [hcovF]
  have heJ' : e ∈ covered G J := covered_mono G (subset_insert ..) heF'
  have shared (w : V) (hw : w ∈ covered G E) (hf : fresh G E w = {d, e}) :
      (fresh G F w).Nonempty ∧ w ∈ dead G J := by
    have hwg : w ≠ g := fun h => hgE (h ▸ hw)
    have hwF : w ∈ covered G F := by simp [hcovF, hw]
    have hF : fresh G F w = {d} := by
      rw [fresh_expand G h.left_mem, hP, hf]
      ext z
      simp only [mem_sdiff, mem_insert, mem_singleton]
      grind
    have hL : (fresh G F w).Nonempty := ⟨d, hF.symm ▸ mem_singleton_self _⟩
    exact ⟨hL, dead_of_split G (covered_mono G (subset_insert ..) hwF) hwg hL
      (by rw [hF]; exact singleton_subset_iff.mpr hdJ)⟩
  have hEL : (fresh G F e).Nonempty := ⟨d, (mem_fresh G).mpr ⟨h.far_edge.symm, hdF⟩⟩
  have hED : e ∈ dead G J := dead_of_split G heJ' hge.symm hEL (by
    intro z hz
    have hAdj := (mem_neighborFinset G _ _).mpr ((mem_fresh G).mp hz).1
    rw [hNeighbor] at hAdj
    have hne : z ∉ covered G F := ((mem_fresh G).mp hz).2
    have hsub : ({y, c, a, g} : Finset V) ⊆ covered G F := by
      simp [insert_subset_iff, hcovF, h.watchers_mem.1, h.watchers_mem.2, h.left_mem]
    have hzD : z = d := by
      simp only [mem_insert, mem_singleton] at hAdj
      rcases hAdj with hzy | hzc | hzd | hza | hzg
      · exact (hne (hsub (by simp [hzy]))).elim
      · exact (hne (hsub (by simp [hzc]))).elim
      · exact hzd
      · exact (hne (hsub (by simp [hza]))).elim
      · exact (hne (hsub (by simp [hzg]))).elim
    exact hzD ▸ hdJ)
  obtain ⟨hyL, hyD⟩ := shared y h.watchers_mem.1 h.far_left
  obtain ⟨hcL, hcD⟩ := shared c h.watchers_mem.2 h.far_right
  have hD : ({y, c, e} : Finset V) ⊆ dead G J := by simp [insert_subset_iff, hyD, hcD, hED]
  have hDisj := disjoint_dead_of_live G (D := F) (K := {y, c, e}) (by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hyL
    · exact hcL
    · exact hEL)
  have hgain := split_gain_of_deaths G hgF hfgPos hD hDisj
  have hye : y ≠ e := fun h' => heE (h' ▸ h.watchers_mem.1)
  have hce : c ≠ e := fun h' => heE (h' ▸ h.watchers_mem.2)
  have hcard : ({y, c, e} : Finset V).card = 3 := by simp [h.watchers_distinct, hye, hce]
  rw [hcard] at hgain
  have hsize := card_insert_expanded G hfgPos
  have hsize' := card_le_card heF.core_subset
  change (insert g F).card = F.card + 1 at hsize
  change C.card ≤ F.card at hsize'
  have hxF' : credit G E - 1 ≤ credit G F := by
    change credit G E + 3 * (2 : ℕ) - 7 ≤ credit G F at hxF
    omega
  have heJ0 : Expands G C J := heJ
  exact heJ0.progress (by dsimp only [J]; omega) (by dsimp only [J]; omega)

private theorem close_of_hit (h : PairChain G C E a b y c d e)
    (hd : ∀ w, 5 ≤ G.degree w) (hn : ¬ Progress G C)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    (hh : d ∈ fresh G E a ∨ e ∈ fresh G E a) : Progress G C := by
  rcases hh with hd' | he
  · by_cases he : e ∈ fresh G E a
    · exact h.close_both hd' he
    · exact h.swap_far.close_one hd hn hs hm hd' he
  · by_cases hd' : d ∈ fresh G E a
    · exact h.close_both hd' he
    · exact h.close_one hd hn hs hm he hd'

private theorem extend (h : PairChain G C E a b y c d e)
    (hd : ∀ w, 5 ≤ G.degree w) (hn : ¬ Progress G C)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card)
    (hnd : d ∉ fresh G E a) (hne : e ∉ fresh G E a) :
    ∃ g j, E.card < (insert a E).card ∧ PairChain G C (insert a E) g j y c d e := by
  obtain ⟨g, j, hgj, hP⟩ := card_eq_two.mp h.left_card
  have hg : g ∈ fresh G E a := by simp [hP]
  have hj : j ∈ fresh G E a := by simp [hP]
  have hgE := ((mem_fresh G).mp hg).2
  have hjE := ((mem_fresh G).mp hj).2
  obtain ⟨hgB, _, hgF⟩ := h.ordinary_child hd hn hs hm hg hj hgj
    (fun e => hnd (e ▸ hg)) (fun e => hne (e ▸ hg))
  obtain ⟨hjB, _, hjF⟩ := h.ordinary_child hd hn hs hm hj hg hgj.symm
    (fun e => hnd (e ▸ hj)) (fun e => hne (e ▸ hj))
  have hEq : fresh G E a = fresh G E b :=
    eq_of_subset_of_card_le (by simp [hP, insert_subset_iff, hgB, hjB])
      (by rw [h.left_card, h.right_card])
  have hp := card_pos.mpr ⟨g, hg⟩
  have he := h.expands.step h.left_mem hp
  have hbF' := covered_mono G (subset_insert a E) h.right_mem
  have hlB : (fresh G E b).Nonempty := ⟨g, hgB⟩
  have hDead := dead_of_split G hbF' h.distinct.symm hlB
    (hEq ▸ expand_cover_fresh G h.left_mem)
  have hg' := split_gain_of_deaths G h.left_mem hp
    (singleton_subset_iff.mpr hDead)
    (disjoint_dead_of_live G (K := {b}) (by simpa using hlB))
  rw [h.left_card, card_singleton] at hg'
  have hCard := card_insert_expanded G hp
  have hB := h.budget
  have hwNew {v : V} (hv : v ∉ covered G E) : v ∉ covered G C :=
    fun hw => hv (h.expands.cover_subset hw)
  have hDisj : Disjoint ({d, e} : Finset V) (fresh G E a) := by
    rw [Finset.disjoint_left]
    intro v hv hvA
    rcases mem_insert.mp hv with rfl | hv
    · exact hnd hvA
    · obtain rfl := mem_singleton.mp hv
      exact hne hvA
  have hLeft : fresh G (insert a E) y = {d, e} := by
    rw [fresh_expand G h.left_mem, h.far_left, sdiff_eq_left.mpr hDisj]
  have hRight : fresh G (insert a E) c = {d, e} := by
    rw [fresh_expand G h.left_mem, h.far_right, sdiff_eq_left.mpr hDisj]
  refine ⟨g, j, by omega, he, by omega, expand_cover_fresh G h.left_mem hg,
    expand_cover_fresh G h.left_mem hj, hwNew hgE, hwNew hjE, hgF, hjF, hgj,
    ⟨covered_mono G (subset_insert ..) h.watchers_mem.1,
      covered_mono G (subset_insert ..) h.watchers_mem.2⟩,
    h.watchers_distinct, ?_, hLeft, hRight, h.far_edge, h.far_degrees, ?_⟩
  · exact ⟨fun e => hgE (e.symm ▸ h.watchers_mem.1), fun e => hgE (e.symm ▸ h.watchers_mem.2),
      fun e => hjE (e.symm ▸ h.watchers_mem.1), fun e => hjE (e.symm ▸ h.watchers_mem.2)⟩
  · intro w hw hwC hwL
    rw [covered_expand G h.left_mem, mem_union] at hw
    rcases hw with hwE | hwP
    · have hl : (fresh G E w).Nonempty := by
        obtain ⟨v, hv⟩ := hwL
        rw [fresh_expand G h.left_mem] at hv
        exact ⟨v, (mem_sdiff.mp hv).1⟩
      have hwS := h.frontier w hwE hwC hl
      simp only [mem_insert, mem_singleton] at hwS ⊢
      rcases hwS with rfl | rfl | rfl | rfl
      · obtain ⟨v, hv⟩ := hwL
        exact (fresh_not_core G hv (mem_insert_self ..)).elim
      · rw [(mem_dead G).mp hDead |>.2.2] at hwL
        exact (not_nonempty_empty hwL).elim
      · tauto
      · tauto
    · rw [hP] at hwP
      simp only [mem_insert, mem_singleton] at hwP ⊢
      tauto

/-- Griggs–Wu, Lemma 4. The chain advances by expanding one vertex of a
pair and killing the other. A split that reaches the far pair closes the
chain, and a split that returns to the original tree pays for itself by
killing old leaves. A strictly larger expanded set makes induction finite. -/
theorem progress (h : PairChain G C E a b y c d e)
    (hd : ∀ w, 5 ≤ G.degree w)
    (hs : ∀ w ∈ covered G C, (fresh G C w).card ≤ 1)
    (hm : ∀ w ∉ covered G C, 0 < (touching G C w).card → 3 ≤ (touching G C w).card) :
    Progress G C := by
  by_contra hn
  induction E using (measure fun E : Finset V => Fintype.card V - E.card).wf.induction
      generalizing a b with
  | h E ih =>
    by_cases hhit : d ∈ fresh G E a ∨ e ∈ fresh G E a
    · exact hn (h.close_of_hit hd hn hs hm hhit)
    push Not at hhit
    obtain ⟨g, j, hgrow, hnext⟩ := h.extend hd hn hs hm hhit.1 hhit.2
    have hsize := card_le_univ (insert a E)
    exact ih (insert a E) (by change Fintype.card V - (insert a E).card < Fintype.card V - E.card
                              omega) hnext

end PairChain

end ManyLeaves.Literature.GriggsWu
