module

public import ManyLeaves.External.Simarova.PairPacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (touching mem_touching mem_fresh)

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- During Section 4 an expansion can attach a selected subset of the neighbors
of its center. The connected core still dominates the vertices already attached. -/
structure PartialCover where
  core : Finset V
  vertices : Finset V
  connected : (G.induce (core : Set V)).Connected
  core_subset : core ⊆ vertices
  covered_subset : vertices ⊆ covered G core

namespace PartialCover

/-- Start selective attachment at a state in the closed-neighborhood model. -/
def ofCore (K : Finset V) (hK : (G.induce (K : Set V)).Connected) : PartialCover G :=
  ⟨K, covered G K, hK, sub_covered G K, Subset.rfl⟩

/-- Select the children to attach at a vertex of the partial tree. -/
def attach (S : PartialCover G) (r : V) (U : Finset V)
    (hr : r ∈ S.vertices) (hU : U ⊆ G.neighborFinset r) : PartialCover G where
  core := insert r S.core
  vertices := S.vertices ∪ U
  connected := connected_expand G S.connected (S.covered_subset hr)
  core_subset := by
    rw [insert_subset_iff]
    exact ⟨mem_union_left _ hr, S.core_subset.trans subset_union_left⟩
  covered_subset := by
    refine union_subset (S.covered_subset.trans (covered_mono G (subset_insert _ _))) ?_
    intro v hv
    exact (mem_covered G).mpr (.inr ⟨r, mem_insert_self _ _,
      (G.mem_neighborFinset ..).mp (hU hv)⟩)

/-- In Section 4, a leaf whose only unattached neighbors are reserved can be
counted early. Reserved centers are excluded since they will be expanded. -/
def creditedLeaves (S : PartialCover G) (A B : Finset V) : Finset V :=
  (S.vertices \ (S.core ∪ A)).filter fun v => G.neighborFinset v ⊆ S.vertices ∪ B

/-- Simarova's scaled potential with the Section 4 advance leaf credits. -/
def balance (S : PartialCover G) (A B : Finset V) : ℤ :=
  3 * S.vertices.card + (creditedLeaves G S A B).card - 8 * S.core.card

theorem mem_creditedLeaves {S : PartialCover G} {A B : Finset V} {v : V} :
    v ∈ creditedLeaves G S A B ↔
      v ∈ S.vertices ∧ v ∉ S.core ∧ v ∉ A ∧ G.neighborFinset v ⊆ S.vertices ∪ B := by
  simp only [creditedLeaves, mem_filter, mem_sdiff, mem_union, not_or]
  tauto

/-- Moving reserved children into the tree preserves advance credits as long
as previously credited leaves are kept out of the expanded core. -/
theorem creditedLeaves_mono {S T : PartialCover G} {A B A' B' : Finset V}
    (hST : S.vertices ⊆ T.vertices) (hA : A' ⊆ A)
    (hB : S.vertices ∪ B ⊆ T.vertices ∪ B')
    (hkeep : Disjoint (creditedLeaves G S A B) T.core) :
    creditedLeaves G S A B ⊆ creditedLeaves G T A' B' := by
  intro v hv
  obtain ⟨hS, _, hvA, hn⟩ := (mem_creditedLeaves G).mp hv
  exact (mem_creditedLeaves G).mpr ⟨hST hS,
    fun hc => Finset.disjoint_left.mp hkeep hv hc, fun ha => hvA (hA ha), hn.trans hB⟩

theorem balance_gain {S T : PartialCover G} {A B A' B' U : Finset V} {n k : ℕ}
    (hkeep : creditedLeaves G S A B ⊆ creditedLeaves G T A' B')
    (hU : U ⊆ creditedLeaves G T A' B')
    (hdisj : Disjoint (creditedLeaves G S A B) U)
    (hn : S.vertices.card + n ≤ T.vertices.card)
    (hk : T.core.card ≤ S.core.card + k) :
    balance G S A B + (3 * (n : ℤ) + U.card - 8 * (k : ℤ)) ≤ balance G T A' B' := by
  have hm : (creditedLeaves G S A B).card + U.card ≤
      (creditedLeaves G T A' B').card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hkeep hU)
  unfold balance
  omega

/-- At the beginning of Section 4, each old dead leaf retains its credit. -/
theorem credit_le_balance_ofCore {K A B : Finset V}
    (hK : (G.induce (K : Set V)).Connected)
    (hA : ∀ r ∈ A, 0 < (fresh G K r).card) :
    credit G K ≤ balance G (ofCore G K hK) A B := by
  have hsub : dead G K ⊆ creditedLeaves G (ofCore G K hK) A B := by
    intro v hv
    obtain ⟨⟨hs, hk⟩, hn⟩ := (mem_filter.mp hv).imp_left mem_sdiff.mp
    refine (mem_creditedLeaves G).mpr ⟨hs, hk, ?_, hn.trans subset_union_left⟩
    intro ha
    have hp := hA v ha
    have he : fresh G K v = ∅ := sdiff_eq_empty_iff_subset.mpr hn
    simp [he] at hp
  have hm := card_le_card hsub
  unfold credit balance
  change 3 * ((covered G K).card : ℤ) + (dead G K).card - 8 * K.card ≤
    3 * ((covered G K).card : ℤ) + (creditedLeaves G (ofCore G K hK) A B).card - 8 * K.card
  omega

/-- Once all reservations have been attached, covering the remaining
neighbors of the expanded core can only increase the potential. -/
theorem balance_le_credit (S : PartialCover G) :
    balance G S ∅ ∅ ≤ credit G S.core := by
  have hs := card_le_card S.covered_subset
  have hsub : creditedLeaves G S ∅ ∅ ⊆ dead G S.core := by
    intro v hv
    obtain ⟨hvS, hvK, _, hN⟩ := (mem_creditedLeaves G).mp hv
    rw [union_empty] at hN
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨S.covered_subset hvS, hvK⟩,
      hN.trans S.covered_subset⟩
  have hm := card_le_card hsub
  unfold balance credit
  omega

end PartialCover

end ManyLeaves.Literature.Simarova
