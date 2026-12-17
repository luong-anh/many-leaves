module
public import ManyLeaves.DegreeSeven
import Mathlib.Data.Nat.Find

public section
open SimpleGraph
namespace ManyLeaves

/-- Uniform leaf guarantee over the paper's class of labeled n-vertex graphs. -/
@[expose] def GuaranteesLeaves (n d m : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
    (∀ v, d ≤ G.degree v) →
    ∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧ m ≤ (leaves T).card

/-- The paper's ℓ(n,δ) on the feasible domain δ < n. The cap n also gives
a total definition when the graph class is empty. -/
@[expose] noncomputable def guaranteedLeaves (n d : ℕ) : ℕ := by
  classical exact Nat.findGreatest (GuaranteesLeaves n d) n

theorem guaranteedLeaves_spec (n d : ℕ) : GuaranteesLeaves n d (guaranteedLeaves n d) := by
  classical
  apply Nat.findGreatest_spec (Nat.zero_le n)
  intro G _ hG _
  obtain ⟨F,hFG,ht⟩ := hG.exists_isTree_le
  let T := G.toSubgraph F hFG
  have hs := toSubgraph.isSpanning F hFG
  exact ⟨T, hs, (T.spanningCoeEquivCoeOfSpanning hs).isTree_iff.mp ht, Nat.zero_le _⟩

theorem general_guaranteedLeaves {n d : ℕ} (hd : 3 ≤ d) (hn : d < n) :
    eta d (lastStage d) * n ≤ (guaranteedLeaves n d : ℚ) := by
  classical
  let m := ⌈eta d (lastStage d) * n⌉₊
  have hm : GuaranteesLeaves n d m := by
    intro G _ hG hmin
    obtain ⟨T,hs,ht,hl⟩ := general_many_leaves_of_three_le hd hG hmin
    exact ⟨T,hs,ht,Nat.ceil_le.mpr (by simpa using hl)⟩
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨T,_,_,hl⟩ := hm ⊤ SimpleGraph.connected_top (fun v => by simp; omega)
  have hmle : m ≤ n := hl.trans (by simpa using Finset.card_le_univ (leaves T))
  exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_findGreatest hmle hm :
    m ≤ guaranteedLeaves n d))

/-- Theorem 1 in the extremal notation of the paper. -/
theorem degree_seven_guaranteedLeaves {n : ℕ} (hn : 7 < n) :
    (25200 / 46189 : ℚ) * n ≤ (guaranteedLeaves n 7 : ℚ) := by
  simpa only [degree_seven_stages.1, degree_seven_stages.2.2.2.2] using
    (general_guaranteedLeaves (by decide : 3 ≤ 7) hn)

/-- Adjacent degree-one vertices would form an entire two-vertex component. -/
private theorem neighbor_of_leaf {n : ℕ} (hn : 3 ≤ n) {F : SimpleGraph (Fin n)}
    [DecidableRel F.Adj] (hc : F.Connected) {v u : Fin n}
    (hv : F.degree v = 1) (hvu : F.Adj v u) : F.degree u ≠ 1 := by
  intro hu
  obtain ⟨_,_,uniqV⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  obtain ⟨_,_,uniqU⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  let pair : Finset (Fin n) := {u,v}
  have size : pair.card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show pair.card < (Finset.univ : Finset (Fin n)).card by simpa using size.trans_lt (by omega : 2 < n))
  obtain ⟨p⟩ := hc v w
  obtain ⟨e,_,ha,hb⟩ := p.exists_boundary_dart (pair : Set (Fin n)) (by simp [pair]) hw
  have hcases : e.fst = u ∨ e.fst = v := by simpa [pair] using ha
  rcases hcases with h | h
  · have he : F.Adj u e.snd := h ▸ e.adj
    have eq := (uniqU _ he).trans (uniqU _ hvu.symm).symm
    exact hb (by simp [pair,eq])
  · have he : F.Adj v e.snd := h ▸ e.adj
    have eq := (uniqV _ he).trans (uniqV _ hvu).symm
    exact hb (by simp [pair,eq])

/-- A nonempty connected vertex set whose closed neighborhood is the entire graph. -/
@[expose] def ConnectedDominating {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Finset (Fin n)) : Prop :=
  (∃ r, Core G r D) ∧ ∀ v, v ∈ covered G D

/-- The leaf and connected-domination formulations have complementary thresholds. -/
theorem spanning_leaves_iff_connected_domination {n m : ℕ} (hn : 3 ≤ n) (hm : m ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧ m ≤ (leaves T).card) ↔
      ∃ D, ConnectedDominating G D ∧ D.card ≤ n-m := by
  classical
  constructor
  · rintro ⟨T,hs,ht,hl⟩
    let F := T.spanningCoe
    let D := Finset.univ \ leaves T
    have conn : F.Connected := ((T.spanningCoeEquivCoeOfSpanning hs).isTree_iff.mpr ht).connected
    have memD (v : Fin n) : v ∈ D ↔ F.degree v ≠ 1 := by
      simp [D,leaves,F,Subgraph.degree_spanningCoe]
    have dom (v : Fin n) : v ∈ covered G D := by
      by_cases hv : v ∈ D
      · exact subset_covered _ hv
      · have hd : F.degree v = 1 := by simpa [memD] using hv
        obtain ⟨u,hvu,_⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
        exact mem_covered.mpr (.inr ⟨u,(memD _).2 (neighbor_of_leaf hn conn hd hvu),
          T.spanningCoe_le hvu.symm⟩)
    have reach := conn.preconnected.induce_of_degree_eq_one (s := (D : Set (Fin n))) (by
      intro v hv
      have hd : F.degree v = 1 := by simpa [memD] using (show v ∉ D from hv)
      obtain ⟨u,_,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
      exact fun x hx y hy => (hu x hx).trans (hu y hy).symm)
    obtain ⟨r,hr⟩ : D.Nonempty := by
      rcases mem_covered.mp (dom ⟨0,by omega⟩) with h | ⟨r,hr,_⟩
      · exact ⟨_,h⟩
      · exact ⟨r,hr⟩
    refine ⟨D,⟨⟨r,hr,?_⟩, dom⟩, ?_⟩
    · intro H hed v hv
      let incl : F.induce (D : Set (Fin n)) →g H :=
        ⟨Subtype.val, fun {a b} hab => hed a a.property b b.property (T.spanningCoe_le hab)⟩
      exact (reach ⟨r,hr⟩ ⟨v,hv⟩).map incl
    · simp only [D,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
        Fintype.card_fin]
      omega
  · rintro ⟨D,⟨⟨r,hr⟩,dom⟩,hlen⟩
    obtain ⟨T,hs,ht,hL⟩ := tree_of_dominating_core hr dom
    have hcard := Finset.card_le_card hL
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hcard
    exact ⟨T,hs,ht,by omega⟩

/-- The largest connected domination number in the graph class is n − ℓ(n,d):
it is at most k exactly when every graph admits a connected dominating set of size at most k. -/
theorem connected_domination_threshold {n d k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) :
    n - guaranteedLeaves n d ≤ k ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
        (∀ v, d ≤ G.degree v) → ∃ D, ConnectedDominating G D ∧ D.card ≤ k := by
  classical
  have hm : n - (n-k) = k := by omega
  constructor
  · intro bound G _ conn hmin
    obtain ⟨T,hs,ht,hl⟩ := guaranteedLeaves_spec n d G conn hmin
    rw [← hm]
    exact (spanning_leaves_iff_connected_domination hn (Nat.sub_le n k) G).mp
      ⟨T,hs,ht,by omega⟩
  · intro dom
    have hguar : GuaranteesLeaves n d (n-k) := by
      intro G _ conn hmin
      apply (spanning_leaves_iff_connected_domination hn (Nat.sub_le n k) G).mpr
      simpa only [hm] using dom G conn hmin
    have h : n-k ≤ guaranteedLeaves n d := Nat.le_findGreatest (Nat.sub_le n k) hguar
    omega

end ManyLeaves
