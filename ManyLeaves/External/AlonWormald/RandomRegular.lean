module

public import ManyLeaves.External.SpanningTree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ManyLeaves.Literature

open scoped Classical

/-- The finite sample space for a uniform simple regular graph on labeled vertices. -/
noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => ∀ v, G.degree v = d

/-- Large non-leaf counts in random regular graphs (`intro:random`). Fix a
sufficiently large degree before taking the order to infinity along admissible sizes.
The estimate is attributed in v1 to Alon's probabilistic method. A source stating the
random regular form is Alon–Wormald, *High degree graphs contain large-star factors*. -/
noncomputable def AlonWormald.RandomNonleaves : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ α : ℝ, 0 < α →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, d < n → Even (n * d) →
        (1 - α) * ((regularGraphs n d).card : ℝ) ≤
          (((regularGraphs n d).filter fun G => ∀ F : SimpleGraph (Fin n), F ≤ G →
            F.IsTree → (1 - ε) * (Real.log (d + 1) / (d + 1)) * n ≤
              (n : ℝ) - leafCount F).card : ℝ)

/-- The connectedness consequence of Wormald's fixed-degree random regular graph
theorem, expressed in the same finite sample space as the non-leaf estimate. -/
noncomputable def Wormald.ConnectedWithHighProbability : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ α : ℝ, 0 < α → ∃ n₀ : ℕ,
    ∀ n ≥ n₀, d < n → Even (n*d) →
      (1-α) * ((regularGraphs n d).card : ℝ) ≤
        (((regularGraphs n d).filter SimpleGraph.Connected).card : ℝ)

private def cliqueBlocks (m d : ℕ) : SimpleGraph (Fin m × Fin (d+1)) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- Disjoint complete graphs witness nonemptiness of the sample space at every
order divisible by the degree plus one. -/
theorem regularGraphs_nonempty_mul (m d : ℕ) : (regularGraphs (m*(d+1)) d).Nonempty := by
  classical
  let G := cliqueBlocks m d
  let e : Fin m × Fin (d+1) ≃ Fin (m*(d+1)) := finProdFinEquiv
  refine ⟨G.map e.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  have hdmap := SimpleGraph.degree_map_apply G e.toEmbedding v
  simp only [← SimpleGraph.ncard_neighborSet] at hdmap ⊢
  change ((G.map e.toEmbedding).neighborSet (e.toEmbedding v)).ncard = d
  rw [hdmap, SimpleGraph.ncard_neighborSet]
  let f : Fin (d+1) ↪ Fin m × Fin (d+1) := ⟨fun j => (v.1,j), fun _ _ h => congrArg Prod.snd h⟩
  have hneighbor : G.neighborFinset v = (Finset.univ.erase v.2).map f := by
    ext x
    rw [G.mem_neighborFinset]
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    change (v.1 = x.1 ∧ v.2 ≠ x.2) ↔ ∃ j, j ≠ v.2 ∧ (v.1,j) = x
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨x.2, hn.symm, Prod.ext h rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨rfl, hj.symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hneighbor, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- The two high-probability bounds imply arbitrarily large connected witnesses.
Both properties hold on at least three quarters of the same nonempty sample space. -/
theorem AlonWormald.connectedObstructions (nonleaves : RandomNonleaves)
    (connectivity : Wormald.ConnectedWithHighProbability) :
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ N : ℕ,
      ∃ n ≥ N, d < n ∧ ∃ G : SimpleGraph (Fin n),
        (∀ v, G.degree v = d) ∧ G.Connected ∧
        ∀ F : SimpleGraph (Fin n), F ≤ G → F.IsTree →
          (1 - ε) * (Real.log (d + 1) / (d + 1)) * n ≤ (n : ℝ) - leafCount F := by
  classical
  intro ε hε
  obtain ⟨d₀, h₀⟩ := nonleaves ε hε
  refine ⟨max d₀ 3, ?_⟩
  intro d hd N
  obtain ⟨a, ha⟩ := h₀ d ((le_max_left _ _).trans hd) (1/4) (by norm_num)
  obtain ⟨b, hb⟩ := connectivity d ((le_max_right _ _).trans hd) (1/4) (by norm_num)
  let t := max N (max a b) + 1
  let n := (2*t)*(d+1)
  have ht : max N (max a b) < t := Nat.lt_succ_self _
  have ht1 : 1 ≤ t := by omega
  have htn : t ≤ n := by dsimp [n]; nlinarith
  have hdn : d < n := by dsimp [n]; nlinarith
  have hent : Even (n*d) := by
    refine ⟨t*(d+1)*d, ?_⟩
    unfold n
    ring
  have hA := ha n ((le_max_left a b).trans ((le_max_right N (max a b)).trans ht.le) |>.trans htn) hdn hent
  have hB := hb n ((le_max_right a b).trans ((le_max_right N (max a b)).trans ht.le) |>.trans htn) hdn hent
  let R := regularGraphs n d
  let Good (G : SimpleGraph (Fin n)) := ∀ F : SimpleGraph (Fin n), F ≤ G → F.IsTree →
    (1 - ε) * (Real.log (d + 1) / (d + 1)) * n ≤ (n : ℝ) - leafCount F
  let A := R.filter Good
  let B := R.filter SimpleGraph.Connected
  have hpos : 0 < (R.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (regularGraphs_nonempty_mul (2*t) d)
  have hinter : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : A ∪ B ⊆ R := Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub
    have hsum := Finset.card_union_add_card_inter A B
    rw [hempty, Finset.card_empty, add_zero] at hsum
    have hab : ((A.card : ℝ) + B.card) ≤ R.card := by exact_mod_cast hsum.symm.trans_le hcard
    change (1 - 1/4) * (R.card : ℝ) ≤ A.card at hA
    change (1 - 1/4) * (R.card : ℝ) ≤ B.card at hB
    linarith only [hpos, hab, hA, hB]
  obtain ⟨G, hG⟩ := hinter
  have hGA := Finset.mem_filter.mp (Finset.mem_inter.mp hG).1
  have hGB := Finset.mem_filter.mp (Finset.mem_inter.mp hG).2
  exact ⟨n, (le_max_left N _).trans (ht.le.trans htn), hdn, G,
    (Finset.mem_filter.mp hGA.1).2, hGB.2, hGA.2⟩

end ManyLeaves.Literature
