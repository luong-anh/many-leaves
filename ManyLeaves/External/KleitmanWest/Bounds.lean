module

public import ManyLeaves.External.SpanningTree

public section
namespace ManyLeaves.Literature.KleitmanWest

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Kleitman–West, Theorem 2** (`ext:kw3`). The degree-three guarantee. -/
theorem degreeThree (hc : G.Connected) (hd : ∀ v, 3 ≤ G.degree v) :
    HasLeafBound G ((Fintype.card V : ℚ) / 4 + 2) := by sorry

/-- **Kleitman–West, Theorem 4** (`ext:kw4`). The degree-four guarantee. -/
theorem degreeFour (hc : G.Connected) (hd : ∀ v, 4 ≤ G.degree v) :
    HasLeafBound G ((2 * (Fintype.card V : ℚ) + 8) / 5) := by sorry

/-- **Kleitman–West, Theorem 1** (`intro:sharpness`), on orders divisible by
the degree plus one. These witnesses preclude a larger leading coefficient. -/
theorem upperBound {n d : ℕ} (hd : 3 ≤ d) (hn : d < n) (hdiv : (d+1) ∣ n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj), H.Connected ∧
      (∀ v, d ≤ H.degree v) ∧ ∀ F : SimpleGraph (Fin n), F ≤ H → F.IsTree →
        (leafCount F : ℚ) ≤ (((d : ℚ) - 2) / (d + 1)) * n + 2 := by sorry

end ManyLeaves.Literature.KleitmanWest
