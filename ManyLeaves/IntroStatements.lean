module

public import ManyLeaves.StatementBridges
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import ManyLeaves.External.Alon.Bound
public import ManyLeaves.External.AlonWormald.RandomRegular
public import ManyLeaves.External.CaroWestYuster.ConnectedDomination
public import ManyLeaves.External.GriggsWu.Bounds
public import ManyLeaves.External.KleitmanWest.DegreeThree
public import ManyLeaves.External.KleitmanWest.DegreeFour
public import ManyLeaves.External.KleitmanWest.UpperBound
public import ManyLeaves.External.Simarova.Bound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

public section
open Finset SimpleGraph
open scoped Classical
namespace ManyLeaves.Paper

/-- The uniform guarantee exists and is greatest on feasible graph orders. -/
theorem guarantee_iff {n d m : ℕ} (hn : d < n) :
    m ≤ guaranteedLeaves n d ↔ GuaranteesLeaves n d m := by
  classical
  constructor
  · intro hm G _ hc hd
    obtain ⟨T, hs, ht, hl⟩ := guaranteedLeaves_spec n d G hc hd
    exact ⟨T, hs, ht, hm.trans hl⟩
  · intro h
    let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨T, _, _, hm⟩ := h ⊤ SimpleGraph.connected_top (fun v => by simp; omega)
    exact Nat.le_findGreatest (hm.trans (by simpa using card_le_univ (leaves T))) h

/-- The divisible-order witnesses bound the uniform guarantee from above. -/
theorem kleitmanWest_divisible_upper {n d : ℕ}
    (hd : 3 ≤ d) (hn : d < n) (hdiv : (d + 1) ∣ n) :
    (guaranteedLeaves n d : ℚ) ≤ (((d : ℚ) - 2) / (d + 1)) * n + 2 := by
  obtain ⟨G, inst, hc, hdeg, hupper⟩ :=
    Literature.KleitmanWest.divisibleOrderUpperBound hd hn hdiv
  let := inst
  obtain ⟨T, hs, ht, hleaf⟩ := guaranteedLeaves_spec n d G hc hdeg
  have hbound : Literature.HasLeafBound G (guaranteedLeaves n d : ℚ) :=
    (leafBound_iff_subgraph _ _).mpr ⟨T, hs, ht, by exact_mod_cast hleaf⟩
  obtain ⟨F, hFG, htF, hlF⟩ := hbound
  exact hlF.trans (hupper F hFG htF)

/-- At any fixed degree at least three, a larger coefficient than Linial's
fails for every choice of additive constant. -/
theorem linial_coefficient_sharp {d : ℕ} (hd : 3 ≤ d) {r : ℚ}
    (hr : (((d : ℚ) - 2) / (d + 1)) < r) (c : ℚ) :
    ∃ n : ℕ, d < n ∧ (guaranteedLeaves n d : ℚ) < r * n + c := by
  let slope : ℚ := ((d : ℚ) - 2) / (d + 1)
  have hgap : 0 < r - slope := sub_pos.mpr hr
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 ((2 - c) / (r - slope)))
  let n := (d + 1) * m
  have hmpos : 0 < m := by
    exact_mod_cast (le_max_left _ _).trans_lt hm
  have hmn : m ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  have hdn : d < n := (Nat.lt_succ_self d).trans_le (Nat.le_mul_of_pos_right _ hmpos)
  have hbound := kleitmanWest_divisible_upper hd hdn (show (d + 1) ∣ n from ⟨m, rfl⟩)
  change (guaranteedLeaves n d : ℚ) ≤ slope * n + 2 at hbound
  have hdiff := (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hm)
  have hmnq : (m : ℚ) ≤ n := by exact_mod_cast hmn
  have hdiff' := hdiff.trans_le (mul_le_mul_of_nonneg_right hmnq hgap.le)
  exact ⟨n, hdn, hbound.trans_lt (by linarith only [hdiff'])⟩

/-- The paper's extremal identity (`intro:domination`) in threshold form.
The domain excludes the two-vertex case. -/
theorem intro_domination {n d k : ℕ} (hn : 3 ≤ n) (_hd : d < n) (hk : k ≤ n) :
    n - guaranteedLeaves n d ≤ k ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
        (∀ v, d ≤ G.degree v) → ∃ D, ConnectedDominating G D ∧ D.card ≤ k :=
  connected_domination_threshold hn hk

/-- The threshold identity is attained by some feasible graph
(`intro:domination`). Its minimum connected dominating-set size realizes the
worst case over the given graph class. -/
theorem domination_attained {n d : ℕ} (hn : 3 ≤ n) (hd : d < n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧
      (∀ v, d ≤ G.degree v) ∧
      (∃ D, ConnectedDominating G D ∧ D.card = n - guaranteedLeaves n d) ∧
      (∀ D, ConnectedDominating G D → n - guaranteedLeaves n d ≤ D.card) := by
  classical
  let k := n - guaranteedLeaves n d
  have upper := (connected_domination_threshold hn (Nat.sub_le n (guaranteedLeaves n d))).mp
    (show n - guaranteedLeaves n d ≤ k from le_rfl)
  by_cases hz : k = 0
  · let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hm (v : Fin n) : d ≤ (⊤ : SimpleGraph (Fin n)).degree v := by simp; omega
    obtain ⟨D, hD, hb⟩ := upper ⊤ connected_top hm
    exact ⟨⊤, inferInstance, connected_top, hm, ⟨D, hD, by omega⟩, fun D _ => by omega⟩
  · have hnot : ¬ (n - guaranteedLeaves n d ≤ k-1) := by omega
    have hnot' := mt (connected_domination_threshold hn
      ((Nat.sub_le k 1).trans (Nat.sub_le n (guaranteedLeaves n d)))).mpr hnot
    push Not at hnot'
    obtain ⟨G, inst, hc, hm, lower⟩ := hnot'
    let := inst
    obtain ⟨D, hD, hupper⟩ := upper G hc hm
    have hlow (D) (hD : ConnectedDominating G D) : k ≤ D.card := by
      have := lower D hD
      omega
    exact ⟨G, inst, hc, hm, ⟨D, hD, le_antisymm hupper (hlow D hD)⟩, hlow⟩

private theorem degree_le_deleteEdge_add_one {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (u v x : V) :
    H.degree x ≤ (H.deleteEdges {s(u,v)}).degree x + 1 := by
  classical
  let y := if x = u then v else u
  have hs : H.neighborFinset x ⊆ insert y ((H.deleteEdges {s(u,v)}).neighborFinset x) := by
    intro w hw
    have ha := (H.mem_neighborFinset x w).mp hw
    by_cases hpair : s(x,w) = s(u,v)
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [y]
      · simp [y, ha.ne]
    · simp [ha, hpair]
  exact (card_le_card hs).trans (card_insert_le ..)

/-- Exact-degree reduction for applying a minimum-degree guarantee to graphs
whose minimum degree is at least the cited value. -/
theorem exactMinimumSpanningSubgraph {n d : ℕ} (_hd : 3 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.Connected ∧ H.minDegree = d := by
  classical
  let feasible (H : SimpleGraph (Fin n)) := H ≤ G ∧ H.Connected ∧ ∀ v, d ≤ (H.neighborSet v).ncard
  let candidates := univ.filter feasible
  have hw : G ∈ candidates := mem_filter.mpr ⟨mem_univ _, le_rfl, hc, fun v => by rw [G.ncard_neighborSet]; exact hmin v⟩
  obtain ⟨H, hH, hsmall⟩ := exists_min_image candidates (fun H => H.edgeSet.ncard) ⟨G, hw⟩
  obtain ⟨hle, hconn, hdeg⟩ := (mem_filter.mp hH).2
  have hdegrees (v : Fin n) : d ≤ H.degree v := by
    have h := hdeg v
    rwa [H.ncard_neighborSet] at h
  let : Nonempty (Fin n) := hc.nonempty
  obtain ⟨x, hx⟩ := H.exists_minimal_degree_vertex
  refine ⟨H, inferInstance, hle, hconn, le_antisymm ?_ (H.le_minDegree_of_forall_le_degree _ hdegrees)⟩
  by_contra! hlt
  have hlarge (x : Fin n) : d + 1 ≤ H.degree x :=
    Nat.succ_le_of_lt (hlt.trans_le (H.minDegree_le_degree x))
  have hnot : ¬ H.IsAcyclic := by
    intro ha
    have hn : d < n := (hdegrees x).trans_lt (by simpa using H.degree_lt_card_verts x)
    let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨w, hw⟩ := (show H.IsTree from ⟨hconn, ha⟩).exists_vert_degree_one_of_nontrivial
    have := hlarge w
    omega
  rw [isAcyclic_iff_forall_adj_isBridge] at hnot
  push Not at hnot
  obtain ⟨u, v, huv, hbridge⟩ := hnot
  let K := H.deleteEdges {s(u,v)}
  have hKH : K ≤ H := H.deleteEdges_le _
  have hcK : K.Connected := hconn.preconnected.connected_deleteEdges_of_not_isBridge hbridge
  have hdK (x : Fin n) : d ≤ (K.neighborSet x).ncard := by
    have h := degree_le_deleteEdge_add_one H u v x
    rw [← SimpleGraph.ncard_neighborSet (G := H), ← SimpleGraph.ncard_neighborSet
      (G := H.deleteEdges {s(u,v)})] at h
    have h' := hlarge x
    rw [← SimpleGraph.ncard_neighborSet (G := H)] at h'
    unfold K
    omega
  have hk : K ∈ candidates := mem_filter.mpr ⟨mem_univ _, hKH.trans hle, hcK, hdK⟩
  have hltK : K < H := lt_of_le_not_ge hKH (fun h => by simpa [K] using h huv)
  exact (not_lt_of_ge (hsmall K hk)) (Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr hltK))


private theorem rationalGuarantee {n d : ℕ} (hn : d < n) (q : ℚ)
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      (∀ v, d ≤ G.degree v) → Literature.HasLeafBound G q) :
    q ≤ (guaranteedLeaves n d : ℚ) := by
  have hguar : GuaranteesLeaves n d ⌈q⌉₊ := by
    intro G _ hc hd
    obtain ⟨T, hs, ht, hT⟩ := (leafBound_iff_subgraph G q).mp (h G hc hd)
    exact ⟨T, hs, ht, Nat.ceil_le.mpr hT⟩
  exact (Nat.le_ceil q).trans (by exact_mod_cast (guarantee_iff hn).mpr hguar)

private theorem transportLeafBound {n : ℕ} {G H : SimpleGraph (Fin n)} (hHG : H ≤ G)
    {q : ℚ} (h : Literature.HasLeafBound H q) : Literature.HasLeafBound G q := by
  obtain ⟨F, hFH, htree, hleaf⟩ := h
  exact ⟨F, hFH.trans hHG, htree, hleaf⟩

/-- Kleitman–West's degree-three guarantee with its additive term. -/
theorem kleitmanWest_degree3 {n : ℕ} (hn : 3 < n) : (n : ℚ) / 4 + 2 ≤ guaranteedLeaves n 3 := by
  apply rationalGuarantee hn
  intro G _ hc hm
  simpa only [Fintype.card_fin] using Literature.KleitmanWest.degreeThree (Fin n) G hc hm

/-- Kleitman–West's degree-four guarantee with its additive term. -/
theorem kleitmanWest_degree4 {n : ℕ} (hn : 4 < n) : (2 * (n : ℚ) + 8) / 5 ≤ guaranteedLeaves n 4 := by
  apply rationalGuarantee hn
  intro G _ hc hm
  simpa only [Fintype.card_fin] using Literature.KleitmanWest.degreeFour (Fin n) G hc hm

/-- Griggs–Wu's degree-five guarantee transported from the exact-minimum statement. -/
theorem griggsWu_degree5 {n : ℕ} (bound : Literature.GriggsWu.DegreeFiveBound (Fin n))
    (hn : 5 < n) : (n : ℚ) / 2 + 2 ≤ guaranteedLeaves n 5 := by
  apply rationalGuarantee hn
  intro G _ hc hm
  obtain ⟨H, inst, hle, hconn, hdeg⟩ := exactMinimumSpanningSubgraph (by decide : 3 ≤ 5) G hc hm
  let := inst
  simpa only [Fintype.card_fin] using transportLeafBound hle (bound H hconn hdeg)

/-- Linial's conjecture at a fixed degree (`intro:linial`). The additive constant
is chosen before the order of the graph. -/
def LinialAt (d : ℕ) : Prop :=
  ∃ c : ℚ, ∀ n : ℕ, d < n →
    (((d : ℚ) - 2) / (d + 1)) * n + c ≤ (guaranteedLeaves n d : ℚ)

/-- The cited small-degree results settle Linial's conjecture in degrees 3–5. -/
theorem linial_small {d : ℕ}
    (griggsWu : ∀ n, Literature.GriggsWu.DegreeFiveBound (Fin n))
    (hd : 3 ≤ d) (h5 : d ≤ 5) : LinialAt d := by
  interval_cases d
  · refine ⟨2, fun n hn => ?_⟩
    convert kleitmanWest_degree3 hn using 1; push_cast; ring
  · refine ⟨8/5, fun n hn => ?_⟩
    convert kleitmanWest_degree4 hn using 1; push_cast; ring
  · refine ⟨2, fun n hn => ?_⟩
    convert griggsWu_degree5 (griggsWu n) hn using 1; push_cast; ring

/-- Failure of Linial's conjecture for every sufficiently large minimum degree
(`intro:failure`). -/
theorem linial_failure (alonWormald : Literature.AlonWormald.RandomNonleaves)
    (wormald : Literature.Wormald.ConnectedWithHighProbability) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ¬ LinialAt d := by
  classical
  obtain ⟨d₀, badGraphs⟩ := Literature.AlonWormald.connectedObstructions alonWormald wormald
    (1/2) (by norm_num)
  refine ⟨max d₀ ⌈Real.exp 8⌉₊, ?_⟩
  intro d hd hlinial
  obtain ⟨c, hguarantee⟩ := hlinial
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hlog : (8 : ℝ) ≤ Real.log (d+1) :=
    (Real.le_log_iff_exp_le hD).mpr <| (Nat.le_ceil _).trans <|
      (show (⌈Real.exp 8⌉₊ : ℝ) ≤ d by exact_mod_cast (le_max_right d₀ _).trans hd).trans
        (le_add_of_nonneg_right zero_le_one)
  let margin : ℝ := (1 - 1/2) * (Real.log (d + 1) / (d + 1)) - 3/(d+1)
  have hmargin : 0 < margin := by
    unfold margin
    rw [← mul_div_assoc, ← sub_div, div_pos_iff_of_pos_right hD]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (-(c : ℝ) / margin)
  obtain ⟨n, hn, hdlt, G, hregular, hc, hbad⟩ :=
    badGraphs d ((le_max_left _ _).trans hd) N
  have hstrict := (div_lt_iff₀ hmargin).mp
    (hN.trans_le (by exact_mod_cast hn : (N : ℝ) ≤ n))
  obtain ⟨T, hs, ht, hl⟩ := guaranteedLeaves_spec n d G hc (fun v => (hregular v).ge)
  let F := T.spanningCoe
  have hFt : F.IsTree := (T.spanningCoeEquivCoeOfSpanning hs).isTree_iff.mpr ht
  have hcnt : Literature.leafCount F = (leaves T).card := by
    simp [F, Literature.leafCount, leaves, Subgraph.degree_spanningCoe]
  have hno := hbad F T.spanningCoe_le hFt
  rw [hcnt] at hno
  have hleaf : (guaranteedLeaves n d : ℝ) ≤ ((leaves T).card : ℝ) := by exact_mod_cast hl
  have hq := hguarantee n hdlt
  have hqr : (((d : ℝ) - 2) / (d + 1)) * n + (c : ℝ) ≤ (guaranteedLeaves n d : ℝ) := by
    exact_mod_cast hq
  have hslope : (((d : ℝ) - 2) / (d + 1)) = 1 - 3 / (d + 1) := by
    field_simp
    ring
  rw [hslope] at hqr
  dsimp [margin] at hstrict
  nlinarith only [hleaf, hno, hqr, hstrict]

/-- Inheriting the Simarova guarantee (`intro:inherited`). -/
theorem simarova_inherited {n d : ℕ} (simarova : Literature.Simarova.DegreeSixBound (Fin n))
    (hd : 6 ≤ d) (hn : d < n) :
    (11 / 21 : ℚ) * n ≤ (guaranteedLeaves n d : ℚ) := by
  apply rationalGuarantee hn
  intro G _ hc hm
  obtain ⟨H, inst, hle, hconn, hdeg⟩ := exactMinimumSpanningSubgraph (by decide : 3 ≤ 6) G hc
    (fun v => hd.trans (hm v))
  let := inst
  simpa only [Fintype.card_fin] using transportLeafBound hle (simarova H hconn hdeg)

/-- **Remark 10** (`rem:small-compare`). For every feasible graph order in degrees
three through six, the cited guarantees are strictly stronger than the recurrence. -/
theorem small_degree_stronger_guarantee {n d : ℕ}
    (griggsWu : Literature.GriggsWu.DegreeFiveBound (Fin n))
    (simarova : Literature.Simarova.DegreeSixBound (Fin n))
    (hd : 3 ≤ d) (h6 : d ≤ 6) (hn : d < n) :
    eta d (lastStage d) * n < (guaranteedLeaves n d : ℚ) := by
  obtain ⟨h3,h4,h5,h6'⟩ := small_degree_comparison
  have hnq : (0 : ℚ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  interval_cases d
  · exact (mul_lt_mul_of_pos_right h3 hnq).trans_le
      (by linarith only [kleitmanWest_degree3 hn])
  · exact (mul_lt_mul_of_pos_right h4 hnq).trans_le
      (by linarith only [kleitmanWest_degree4 hn])
  · exact (mul_lt_mul_of_pos_right h5 hnq).trans_le
      (by linarith only [griggsWu_degree5 griggsWu hn])
  · exact (mul_lt_mul_of_pos_right h6' hnq).trans_le (simarova_inherited simarova le_rfl hn)

/-- The cited domination bound of Alon gives an explicit leaf ratio
(`intro:best-known`). -/
theorem alon_leaf_ratio {n d : ℕ} (hd : 3 ≤ d) (hn : d < n) :
    (1 - (Real.log (d + 1) + 4) / (d + 1)) * n + 2 ≤
      (guaranteedLeaves n d : ℝ) := by
  classical
  obtain ⟨G, inst, hc, hm, _, lower⟩ := domination_attained (by omega : 3 ≤ n) hn
  let := inst
  obtain ⟨D, hD, hb⟩ := Literature.Alon.bound G hd hc hm
  have hk := lower D ((connectedDominating_iff G D).mpr hD)
  have hcast := (Nat.cast_le (α := ℝ)).mpr hk
  have hL : guaranteedLeaves n d ≤ n := Nat.findGreatest_le _
  rw [Nat.cast_sub hL] at hcast
  rw [Fintype.card_fin] at hb
  have hs : (n : ℝ) * (Real.log (d+1) + 4) / (d+1) =
      ((Real.log (d+1) + 4) / (d+1)) * n := by ring
  rw [hs] at hb
  linarith

/-- The earlier Alon coefficient already exceeds 11/21 at degree thirteen
(`intro:best-known`). -/
theorem alon_degree13 : (11 / 21 : ℝ) < 1 - (Real.log 14 + 4) / 14 := by
  have h : Real.log 14 < (8 / 3 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

namespace Complexity

/-- Self-delimiting binary input for a verifier on an instance and a certificate. -/
def encodePair (x : List Bool × List Bool) : List Bool :=
  List.replicate x.1.length true ++ false :: (x.1 ++ x.2)

/-- The usual polynomial-time verifier definition of NP for binary languages. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (p : Polynomial ℕ) (accept : List Bool × List Bool → Bool),
    PolynomialTime encodePair (fun b => [b]) accept ∧
    ∀ x, x ∈ L ↔ ∃ y, y.length ≤ p.eval x.length ∧ accept (x,y) = true

/-- The degree-four maximum leaf decision problem of Garey–Johnson ND2.
A unary target suffices because no valid target exceeds the order. -/
def leafDecision4 : Set (List Bool) :=
  {x | ∃ (n : ℕ) (G : AdjMatrix n) (k : ℕ),
    x = encodeMatrix ⟨n, G⟩ ++ List.replicate k true ∧ k ≤ n ∧
    (∀ v, G.toSimpleGraph.degree v = 4) ∧
    ∃ T : G.toSimpleGraph.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧ k ≤ (leaves T).card}

/-- Garey–Johnson ND2 (`intro:hardness`), polynomial many-one NP-hardness
of the threshold problem on 4-regular graphs. -/
def GareyJohnsonDegreeFourHard : Prop :=
  ∀ L, InNP L → ∃ f : List Bool → List Bool,
    PolynomialTime id id f ∧ ∀ x, x ∈ L ↔ f x ∈ leafDecision4

end Complexity
end ManyLeaves.Paper
