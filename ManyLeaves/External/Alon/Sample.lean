module

public import ManyLeaves.External.Alon.ConnectedDomination
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset SimpleGraph
namespace ManyLeaves.Literature.Alon

variable {V : Type*} [DecidableEq V]

/-- Expectation under independent inclusion with the same probability at each
vertex. A finite sum makes the distribution and its normalization explicit. -/
private noncomputable def sampleMean (p : ℝ) (S : Finset V) (f : Finset V → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, p^T.card * (1-p)^(S.card-T.card) * f T

private theorem sampleMean_insert (p : ℝ) {S : Finset V} {a : V} (ha : a ∉ S)
    (f : Finset V → ℝ) :
    sampleMean p (insert a S) f =
      (1-p) * sampleMean p S f + p * sampleMean p S (fun T => f (insert a T)) := by
  unfold sampleMean
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun T hT => ?_
    have hle := card_le_card (mem_powerset.mp hT)
    rw [card_insert_of_notMem ha, show S.card + 1 - T.card = S.card - T.card + 1 by omega, pow_succ]
    ring
  · refine sum_congr rfl fun T hT => ?_
    have hn : a ∉ T := fun haT => ha (mem_powerset.mp hT haT)
    rw [card_insert_of_notMem ha, card_insert_of_notMem hn, Nat.add_sub_add_right, pow_succ]
    ring

omit [DecidableEq V] in
private theorem sampleMean_congr {S : Finset V} (p : ℝ) {f g : Finset V → ℝ}
    (h : ∀ T ⊆ S, f T = g T) : sampleMean p S f = sampleMean p S g :=
  sum_congr rfl fun T hT => congrArg (_ * ·) (h T (mem_powerset.mp hT))

private theorem sampleMean_const (p : ℝ) (S : Finset V) (a : ℝ) :
    sampleMean p S (fun _ => a) = a := by
  induction S using Finset.induction_on with
  | empty => simp [sampleMean]
  | insert v S hv ih => rw [sampleMean_insert p hv, ih]; ring

private theorem sampleMean_restrict (p : ℝ) {U S : Finset V} (hUS : U ⊆ S)
    (f : Finset V → ℝ) :
    sampleMean p S (fun T => f (T ∩ U)) = sampleMean p U f := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases h : S = U
  · subst S
    exact sampleMean_congr p fun T hT => congrArg f (inter_eq_left.mpr hT)
  · have hs : U ⊂ S := ssubset_of_subset_of_ne hUS (Ne.symm h)
    obtain ⟨a, haS, haU⟩ := exists_of_ssubset hs
    let R := S.erase a
    have hUR : U ⊆ R := fun u hu => mem_erase.mpr ⟨fun eq => haU (eq ▸ hu), hUS hu⟩
    have hr : sampleMean p (S.erase a) (fun T => f (T ∩ U)) = sampleMean p U f :=
      ih R (erase_ssubset haS) hUR
    have hi : ∀ T : Finset V, insert a T ∩ U = T ∩ U := by
      intro T
      ext x
      simp only [mem_inter, mem_insert]
      grind
    have he : insert a R = S := insert_erase haS
    rw [← he, sampleMean_insert p (notMem_erase _ _)]
    simp only [hi, hr]
    ring

omit [DecidableEq V] in
private theorem sampleMean_monotone {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset V)
    {f g : Finset V → ℝ} (h : ∀ T ⊆ S, f T ≤ g T) : sampleMean p S f ≤ sampleMean p S g :=
  sum_le_sum fun T hT =>
    mul_le_mul_of_nonneg_left (h T (mem_powerset.mp hT))
      (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _))

omit [DecidableEq V] in
private theorem sampleMean_sum (p : ℝ) (S : Finset V) {ι : Type*} (A : Finset ι)
    (f : ι → Finset V → ℝ) :
    sampleMean p S (fun T => ∑ v ∈ A, f v T) = ∑ v ∈ A, sampleMean p S (f v) := by
  unfold sampleMean
  simp only [mul_sum]
  exact sum_comm

omit [DecidableEq V] in
private theorem sampleMean_add (p : ℝ) (S : Finset V) (f g : Finset V → ℝ) :
    sampleMean p S (fun T => f T + g T) = sampleMean p S f + sampleMean p S g := by
  simp only [sampleMean, mul_add, sum_add_distrib]

private theorem sampleMean_single (p : ℝ) {v : V} {S : Finset V} (hv : v ∈ S) :
    sampleMean p S (fun T => if v ∈ T then 1 else 0) = p := by
  have h := sampleMean_restrict p (singleton_subset_iff.mpr hv) (fun T => if v ∈ T then 1 else 0)
  simp only [mem_inter, mem_singleton_self, and_true] at h
  rw [h, ← insert_empty_eq, sampleMean_insert p (notMem_empty _)]
  simp [sampleMean]

private theorem sampleMean_miss (p : ℝ) {N S : Finset V} (hN : N ⊆ S) :
    sampleMean p S (fun T => if Disjoint T N then 1 else 0) = (1-p)^N.card := by
  have h : sampleMean p S (fun T => if Disjoint T N then 1 else 0) =
      sampleMean p N (fun T => if T = ∅ then 1 else 0) := by
    rw [← sampleMean_restrict p hN]
    exact sampleMean_congr p fun T _ => by simp only [disjoint_iff_inter_eq_empty]
  rw [h]
  unfold sampleMean
  rw [sum_eq_single ∅]
  · simp
  · intro T _ hne
    simp [hne]
  · simp

private theorem sampleMean_selectedReciprocal {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {N S : Finset V} {v : V} (hvN : v ∉ N) (hS : insert v N ⊆ S) :
    sampleMean p S (fun T => if v ∈ T then (1 : ℝ)/((T ∩ N).card + 1) else 0) ≤
      1 / ((N.card : ℝ) + 1) := by
  let f (T : Finset V) := if v ∈ T then (1 : ℝ)/((T ∩ N).card + 1) else 0
  have hi : ∀ T : Finset V, (T ∩ insert v N) ∩ N = T ∩ N := by
    intro T
    ext x
    simp only [mem_inter, mem_insert]
    grind
  have hr : sampleMean p S f = sampleMean p (insert v N) f := by
    rw [← sampleMean_restrict p hS]
    exact sampleMean_congr p fun T _ => by simp [f, hi]
  have hnone : sampleMean p N f = 0 := by
    rw [← sampleMean_const p N 0]
    exact sampleMean_congr p fun T hT => ite_eq_right (fun ht => hvN (hT ht))
  change sampleMean p S f ≤ _
  rw [hr, sampleMean_insert p hvN, hnone, mul_zero, zero_add]
  have hrec : sampleMean p N (fun T => f (insert v T)) =
      sampleMean p N (fun T => (1 : ℝ)/(T.card + 1)) := by
    exact sampleMean_congr p fun T hT => by
      have he : insert v T ∩ N = T := by
        ext u
        simp only [mem_inter, mem_insert]
        grind
      simp [f,he]
  rw [hrec]
  unfold sampleMean
  rw [sum_powerset]
  have hb := selected_reciprocal_le N.card p hp hp1
  refine le_trans ?_ hb
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_powersetCard i N (fun j => p^j * (1-p)^(N.card-j) * (1 / ((j : ℝ)+1)))]
  rw [nsmul_eq_mul]
  ring

omit [DecidableEq V] in
private theorem sampleMean_mul (p a : ℝ) (S : Finset V) (f : Finset V → ℝ) :
    sampleMean p S (fun T => a * f T) = a * sampleMean p S f := by
  simp only [sampleMean, mul_sum]
  exact sum_congr rfl fun T _ => by ring

private theorem exists_le_sampleMean {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset V) (f : Finset V → ℝ) : ∃ T ⊆ S, f T ≤ sampleMean p S f := by
  obtain ⟨T,hT,hmin⟩ := exists_min_image S.powerset f ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  refine ⟨T,mem_powerset.mp hT,?_⟩
  rw [← sampleMean_const p S (f T)]
  exact sampleMean_monotone hp hp1 S fun U hU => hmin U (mem_powerset.mpr hU)

private theorem induced_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (v : (D : Set V)) :
    (G.induce (D : Set V)).degree v = (G.neighborFinset v.val ∩ D).card := by
  have h := congrArg card (G.map_neighborFinset_induce v)
  simp only [card_map, card_neighborFinset_eq_degree, ← ncard_neighborSet] at h ⊢
  refine h.trans (congrArg card ?_)
  ext x
  simp

public section

/-- The sampling estimate in Alon's Theorem 2.3. Use independent vertex selection,
then add undominated vertices. Charge each added vertex at most one unit for
its reciprocal degree, and bound each initially selected vertex using the
binomial estimate for its selected neighbors. -/
theorem sampledDominatingSet {V : Type*} [Fintype V] : SampledDominatingSet V := by
  classical
  intro G _ d hd _ hmin
  let q : ℝ := (d : ℝ) + 1
  let p := Real.log q / q
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : 0 < p := div_pos (Real.log_pos (by dsimp [q]; exact_mod_cast (by omega : 1 < d+1))) hq
  have hp1 : p ≤ 1 := by
    apply (div_le_iff₀ hq).mpr
    linarith [Real.log_le_sub_one_of_pos hq]
  let N (v : V) := G.neighborFinset v
  let Z (v : V) := insert v (N v)
  let missed (T : Finset V) := univ.filter fun v => Disjoint T (Z v)
  let charge (v : V) (T : Finset V) : ℝ :=
    (if v ∈ T then 1 else 0) + 2 * (if Disjoint T (Z v) then 1 else 0) +
      (if v ∈ T then (1 : ℝ) / ((T ∩ N v).card + 1) else 0)
  let f (T : Finset V) := ∑ v : V, charge v T
  have hmean (v : V) : sampleMean p univ (charge v) ≤ p + 3/q := by
    have hmiss : (1-p)^(Z v).card ≤ 1/q := by
      have hcard : d + 1 ≤ (Z v).card := by
        simp only [Z, N, card_insert_of_notMem (G.notMem_neighborFinset_self v), card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (hmin v) 1
      exact (pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (by linarith only [hp]) hcard).trans
        (miss_closedNeighborhood d)
    have hrec := sampleMean_selectedReciprocal hp hp1 (G.notMem_neighborFinset_self v)
      (subset_univ (Z v))
    have hlower : (1 : ℝ) / ((N v).card + 1) ≤ 1/q :=
      one_div_le_one_div_of_le hq (by
        change ((d : ℝ)+1) ≤ ((G.neighborFinset v).card : ℝ)+1
        rw [card_neighborFinset_eq_degree]
        exact_mod_cast Nat.add_le_add_right (hmin v) 1)
    simp only [charge, sampleMean_add, sampleMean_mul, sampleMean_single p (mem_univ v),
      sampleMean_miss p (subset_univ (Z v))]
    have hrec' : sampleMean p univ (fun T => if v ∈ T then (1 : ℝ) / ((T ∩ N v).card + 1) else 0) ≤
        1 / q := hrec.trans hlower
    rw [show 3/q = 3*(1/q) by ring]
    linarith only [hmiss, hrec']
  have hf : sampleMean p univ f ≤ (Fintype.card V : ℝ) * (Real.log (d+1)+3) / (d+1) := by
    unfold f
    rw [sampleMean_sum]
    calc
      _ ≤ ∑ _ : V, (p+3/q) := sum_le_sum fun v _ => hmean v
      _ = _ := by simp [p,q, add_div, mul_add]; ring
  obtain ⟨T, _, hT⟩ := exists_le_sampleMean hp.le hp1 univ f
  let D := T ∪ missed T
  have hsub : T ⊆ D := subset_union_left
  refine ⟨D, ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ D
    · exact .inl hw
    · have hdisj : ¬ Disjoint T (Z w) := fun h => hw (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      obtain ⟨v,hv,hvw⟩ := not_disjoint_iff.mp hdisj
      have hvn : v ∈ G.neighborFinset w := (mem_insert.mp hvw).resolve_left
        (fun h => hw (h ▸ hsub hv))
      exact .inr ⟨v,hsub hv,((G.mem_neighborFinset _ _).mp hvn).symm⟩
  · have hsum : (∑ v : (D : Set V), (1 : ℝ) / ((G.induce (D : Set V)).degree v + 1)) =
        ∑ v ∈ D, (1 : ℝ) / ((N v ∩ D).card + 1) := by
      simp_rw [induced_degree_eq G D]
      exact (sum_subtype D (fun _ => Iff.rfl) (fun v : V => (1 : ℝ) / ((N v ∩ D).card + 1))).symm
    rw [hsum]
    apply le_trans _ (hT.trans hf)
    rw [show (D.card : ℝ) = ∑ _ ∈ D, (1 : ℝ) by simp, ← sum_add_distrib]
    calc
      _ ≤ ∑ v ∈ D, charge v T := by
        apply sum_le_sum
        intro v hv
        by_cases h : v ∈ T
        · have hn : ¬ Disjoint T (Z v) := fun hdis =>
            Finset.disjoint_left.mp hdis h (mem_insert_self ..)
          have hr : (1 : ℝ)/((N v ∩ D).card+1) ≤ 1/((T ∩ N v).card+1) := by
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast Nat.add_le_add_right (card_le_card fun w hw =>
              mem_inter.mpr ⟨(mem_inter.mp hw).2, hsub (mem_inter.mp hw).1⟩) 1
          simp only [charge, ite_eq_left h, ite_eq_right hn]
          linarith only [hr]
        · have hmiss := (mem_filter.mp ((mem_union.mp hv).resolve_left h)).2
          have hr : (1 : ℝ)/((N v ∩ D).card+1) ≤ 1 := (div_le_one (by positivity)).mpr
            (by linarith [show 0 ≤ ((N v ∩ D).card : ℝ) by positivity])
          simp only [charge, ite_eq_right h, ite_eq_left hmiss]
          linarith only [hr]
      _ ≤ ∑ v : V, charge v T := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by
        unfold charge
        split_ifs <;> positivity

end

end ManyLeaves.Literature.Alon
