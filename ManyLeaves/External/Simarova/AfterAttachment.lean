module

public import ManyLeaves.External.Simarova.SingleContact

public section
open Finset SimpleGraph
open ManyLeaves.Literature.KleitmanWest
open ManyLeaves.Literature.GriggsWu (Expands touching mem_touching mem_fresh
  touching_disjoint_dead dead_of_fresh_subset expand_cover_fresh card_insert_expanded)

namespace ManyLeaves.Literature.Simarova

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem old_contact_progress {C K U : Finset V}
    (hbase : covered G C ⊆ covered G K)
    (hrem : ∀ v ∉ covered G K, v ∈ U)
    (hthree : ∀ v ∈ U, 3 ≤ (touching G C v).card)
    (hone : ∀ r ∈ covered G C, (fresh G C r ∩ U).card ≤ 1)
    {r : V} (hr : r ∈ covered G K) (htwo : 2 ≤ (fresh G K r).card) :
    Progress G K := by
  let X := fresh G K r
  let W := X.biUnion (touching G C)
  let D := insert r K
  have htwo : 2 ≤ X.card := htwo
  have hXpos : 0 < X.card := by omega
  have hXout {v : V} (hv : v ∈ X) : v ∉ covered G K := ((mem_fresh G).mp hv).2
  have hXU {v : V} (hv : v ∈ X) : v ∈ U := hrem v (hXout hv)
  have hXcover {v : V} (hv : v ∈ X) : v ∈ covered G D := expand_cover_fresh G hr hv
  have hstep : Expands G K D := (Expands.refl K).step hr hXpos
  have hsubset {w : V} : fresh G K w ⊆ fresh G C w ∩ U := by
    intro v hv
    obtain ⟨ha,hvK⟩ := (mem_fresh G).mp hv
    exact mem_inter.mpr ⟨(mem_fresh G).mpr ⟨ha,fun h => hvK (hbase h)⟩,hrem v hvK⟩
  have hdisj : (X : Set V).PairwiseDisjoint (touching G C) := by
    intro v hv z hz hne
    change Disjoint (touching G C v) (touching G C z)
    rw [Finset.disjoint_left]
    intro w hwv hwz
    obtain ⟨hvw,hwC⟩ := (mem_touching G).mp hwv
    have hzw := ((mem_touching G).mp hwz).1
    have hfresh : {v,z} ⊆ fresh G K w := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨(mem_fresh G).mpr ⟨hvw.symm,hXout hv⟩,
        (mem_fresh G).mpr ⟨hzw.symm,hXout hz⟩⟩
    have hc := (card_le_card (hfresh.trans hsubset)).trans (hone w hwC)
    rw [card_pair hne] at hc
    omega
  have hWcard : 3 * X.card ≤ W.card := by
    rw [card_biUnion hdisj,Nat.mul_comm,← sum_const_nat (by intros; rfl : ∀ v ∈ X, (3 : ℕ) = 3)]
    exact sum_le_sum fun v hv => hthree v (hXU hv)
  have hdead : W.erase r ⊆ dead G D := by
    intro w hw
    obtain ⟨hwr,hwW⟩ := mem_erase.mp hw
    obtain ⟨v,hv,hwv⟩ := mem_biUnion.mp hwW
    obtain ⟨hvw,hwC⟩ := (mem_touching G).mp hwv
    have hf : v ∈ fresh G K w := (mem_fresh G).mpr ⟨hvw.symm,hXout hv⟩
    have hsmall := (card_le_card (hsubset (w := w))).trans (hone w hwC)
    refine dead_of_fresh_subset G hstep.core_subset (hstep.cover_subset (hbase hwC))
      (fun h => (mem_insert.mp h).elim hwr (GriggsWu.fresh_not_core G hf)) ?_
    rw [fresh_singleton G hvw.symm (hXout hv) hsmall]
    exact singleton_subset_iff.mpr (hXcover hv)
  have hnew : Disjoint (dead G K) (W.erase r) := by
    rw [Finset.disjoint_left]
    intro w hw hwr
    obtain ⟨v,hv,hwv⟩ := mem_biUnion.mp (mem_of_mem_erase hwr)
    obtain ⟨hvw,hwC⟩ := (mem_touching G).mp hwv
    exact Finset.disjoint_left.mp (touching_disjoint_dead G (hXout hv)) hw
      ((mem_touching G).mpr ⟨hvw,hbase hwC⟩)
  have hgain := hstep.dead_count hdead hnew
  have herase := pred_card_le_card_erase (s := W) (a := r)
  exact progress_of_counts G hstep (n := X.card) (k := 1) (m := (W.erase r).card)
    hXpos (covered_card_expand G hr).ge (card_insert_expanded G hXpos).le hgain (by omega)

/-- Simarova, Section 4.3 and Section 5. After the reserved vertices have been
attached, the original contacts of each remaining vertex pay for every
expansion with two or more children. Singleton-contact expansions finish
the tree without a second loss in potential. -/
theorem finish_after_attachment (hd : ∀ v, 6 ≤ G.degree v) {C K U : Finset V}
    (hbase : covered G C ⊆ covered G K) (hrem : ∀ v ∉ covered G K, v ∈ U)
    (hthree : ∀ v ∈ U, 3 ≤ (touching G C v).card)
    (hone : ∀ r ∈ covered G C, (fresh G C r ∩ U).card ≤ 1) :
    ∃ D : Finset V, Expands G K D ∧ covered G D = univ ∧ credit G K ≤ credit G D := by
  obtain ⟨D,hKD,hcredit,hstop⟩ := exists_maximal_credit_extension G K
  refine ⟨D,hKD,?_,hcredit⟩
  by_contra hD
  have hbaseD := hbase.trans hKD.cover_subset
  have hremD (v : V) (hv : v ∉ covered G D) : v ∈ U := hrem v fun h => hv (hKD.cover_subset h)
  have hsing (r : V) (hr : r ∈ covered G D) : (fresh G D r).card ≤ 1 := by
    by_contra! h
    exact hstop (old_contact_progress G hbaseD hremD hthree hone hr h)
  have hcontact (v : V) (hv : v ∉ covered G D) : 0 < (touching G D v).card := by
    have hthree' := hthree v (hremD v hv)
    have hsub : touching G C v ⊆ touching G D v := by
      intro w hw
      obtain ⟨hvw,hwC⟩ := (mem_touching G).mp hw
      exact (mem_touching G).mpr ⟨hvw,hbaseD hwC⟩
    have := card_le_card hsub
    omega
  exact hstop (single_contact_progress G hd hsing hcontact hD)

end ManyLeaves.Literature.Simarova
