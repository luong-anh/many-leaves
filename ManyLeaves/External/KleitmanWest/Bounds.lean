module

public import ManyLeaves.External.SpanningTree

@[expose] public section
namespace ManyLeaves.Literature.KleitmanWest

/-- **Kleitman–West, Theorem 2** (`ext:kw3`). The degree-three guarantee. -/
def DegreeThreeBound (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ v, 3 ≤ G.degree v) →
    HasLeafBound G ((Fintype.card V : ℚ) / 4 + 2)

/-- **Kleitman–West, Theorem 4** (`ext:kw4`). The degree-four guarantee. -/
def DegreeFourBound (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ v, 4 ≤ G.degree v) →
    HasLeafBound G ((2 * (Fintype.card V : ℚ) + 8) / 5)

/-- **Kleitman–West, Theorem 1** (`intro:sharpness`), on orders divisible by
the degree plus one. These witnesses preclude a larger leading coefficient. -/
def DivisibleOrderUpperBound : Prop :=
  ∀ {n d : ℕ}, 3 ≤ d → d < n → (d+1) ∣ n →
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj), H.Connected ∧
      (∀ v, d ≤ H.degree v) ∧ ∀ F : SimpleGraph (Fin n), F ≤ H → F.IsTree →
        (leafCount F : ℚ) ≤ (((d : ℚ) - 2) / (d + 1)) * n + 2

end ManyLeaves.Literature.KleitmanWest
