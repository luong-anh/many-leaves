module

public import ManyLeaves.External.Alon.Estimates
public import ManyLeaves.External.Domination
import Mathlib.Tactic.Linarith

public section
open Finset SimpleGraph
namespace ManyLeaves.Literature.Alon

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- If every component of the enlarged set meets the old set and two old
components merge, inclusion induces a strictly smaller set of components. -/
private theorem component_count_drop {D E : Set V} (hDE : D ⊆ E)
    (hcover : ∀ w : E, ∃ v : D, (G.induce E).Reachable ⟨v.val,hDE v.property⟩ w)
    {u v : D} (hsep : ¬ (G.induce D).Reachable u v)
    (hjoin : (G.induce E).Reachable ⟨u.val,hDE u.property⟩ ⟨v.val,hDE v.property⟩) :
    Nat.card (G.induce E).ConnectedComponent < Nat.card (G.induce D).ConnectedComponent := by
  let f := (G.induceHomOfLE hDE).toHom
  let m := ConnectedComponent.map f
  let : Fintype (G.induce D).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (G.induce E).ConnectedComponent := Fintype.ofFinite _
  have hs : Function.Surjective m := by
    intro c
    induction c using ConnectedComponent.ind with
    | h w =>
      obtain ⟨v, hv⟩ := hcover w
      exact ⟨(G.induce D).connectedComponentMk v, ConnectedComponent.sound hv⟩
  have hn : ¬ Function.Injective m := by
    intro hi
    have h := hi (show m ((G.induce D).connectedComponentMk u) =
        m ((G.induce D).connectedComponentMk v) from ConnectedComponent.sound hjoin)
    exact hsep (ConnectedComponent.exact h)
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_surjective_not_injective m hs hn

omit [DecidableRel G.Adj] in
/-- Adding one or both endpoints of an edge merges two components when the
endpoints touch different components of a dominating set. Equal endpoints
give a one-vertex merge. -/
private theorem merge_along {D : Finset V} {u v : (D : Set V)} {x y : V}
    (hx : x = u.val ∨ G.Adj x u.val) (hy : y = v.val ∨ G.Adj y v.val)
    (hxy : x = y ∨ G.Adj x y) (hsep : ¬ (G.induce (D : Set V)).Reachable u v) :
    Nat.card (G.induce (↑(insert x (insert y D)) : Set V)).ConnectedComponent <
      Nat.card (G.induce (D : Set V)).ConnectedComponent := by
  let E : Set V := ↑(insert x (insert y D))
  have hDE : (D : Set V) ⊆ E := fun w hw => mem_insert_of_mem (mem_insert_of_mem hw)
  let xE : E := ⟨x, mem_insert_self ..⟩
  let yE : E := ⟨y, mem_insert_of_mem (mem_insert_self ..)⟩
  have liftReach {a b : E} (h : a.val = b.val ∨ G.Adj a.val b.val) : (G.induce E).Reachable a b := by
    rcases h with he | ha
    · rw [Subtype.ext he]
    · exact (show (G.induce E).Adj a b from ha).reachable
  have hux := (liftReach (a := xE) (b := ⟨u.val, hDE u.property⟩) hx).symm
  have hvy := (liftReach (a := yE) (b := ⟨v.val, hDE v.property⟩) hy).symm
  refine component_count_drop G hDE ?_ hsep (hux.trans ((liftReach (a := xE) (b := yE) hxy).trans hvy.symm))
  intro w
  rcases mem_insert.mp w.property with h | h
  · have eq : w = xE := Subtype.ext h
    exact ⟨u, eq ▸ hux⟩
  · rcases mem_insert.mp h with h | h
    · have eq : w = yE := Subtype.ext h
      exact ⟨v, eq ▸ hvy⟩
    · exact ⟨⟨w.val,h⟩, Reachable.refl _⟩

/-- If a dominating set is disconnected, some edge of the ambient graph
crosses between vertices assigned to different components of the set. -/
private theorem exists_merge_along_edge {D : Finset V} (hc : G.Connected)
    (hdom : ∀ w, w ∈ D ∨ ∃ v ∈ D, G.Adj v w)
    (hdisc : ¬ (G.induce (D : Set V)).Connected) :
    ∃ x y, G.Adj x y ∧ ∃ u v : (D : Set V), (x = u.val ∨ G.Adj x u.val) ∧
      (y = v.val ∨ G.Adj y v.val) ∧ ¬ (G.induce (D : Set V)).Reachable u v := by
  classical
  let H := G.induce (D : Set V)
  have existsNear (x : V) : ∃ u : (D : Set V), x = u.val ∨ G.Adj x u.val := by
    rcases hdom x with h | ⟨v,hv,ha⟩
    · exact ⟨⟨x,h⟩, .inl rfl⟩
    · exact ⟨⟨v,hv⟩, .inr ha.symm⟩
  let p (x : V) : (D : Set V) :=
    if h : x ∈ D then ⟨x,h⟩ else (existsNear x).choose
  have hp (x : V) : x = (p x).val ∨ G.Adj x (p x).val := by
    by_cases h : x ∈ D
    · exact .inl (by simp [p,h])
    · simpa [p,h] using (existsNear x).choose_spec
  by_contra! hno
  have hstep {x y : V} (ha : G.Adj x y) : H.Reachable (p x) (p y) :=
    hno x y ha (p x) (p y) (hp x) (hp y)
  have hwalk {x y : V} (walk : G.Walk x y) : H.Reachable (p x) (p y) := by
    induction walk with
    | nil => exact Reachable.refl _
    | cons ha _ ih => exact (hstep ha).trans ih
  have ⟨x⟩ := hc.nonempty
  let : Nonempty (D : Set V) := ⟨p x⟩
  apply hdisc
  refine ⟨fun u v => ?_⟩
  obtain ⟨walk⟩ := hc u.val v.val
  simpa [p, u.property, v.property] using hwalk walk

/-- Alon's connected extension argument, bounded by the affine function with
slope one above the threshold. The induction potential contains
`min c (n/(k+1))` to pay for the second vertex in merges below the threshold. -/
theorem connectDominating {k : ℕ} (_hk : 3 ≤ k) (hc : G.Connected)
    (hmin : ∀ v, k ≤ G.degree v) (D : Finset V)
    (hdom : ∀ w, w ∈ D ∨ ∃ v ∈ D, G.Adj v w) :
    ∃ C : Finset V, IsConnectedDominating G C ∧
      (C.card : ℝ) + 2 ≤ (D.card : ℝ) +
        (Nat.card (G.induce (D : Set V)).ConnectedComponent : ℝ) +
        min (Nat.card (G.induce (D : Set V)).ConnectedComponent : ℝ)
          ((Fintype.card V : ℝ) / (k+1)) := by
  classical
  let nOver : ℝ := (Fintype.card V : ℝ) / (k+1)
  let c (S : Finset V) := Nat.card (G.induce (S : Set V)).ConnectedComponent
  have ⟨r⟩ := hc.nonempty
  have hnOver : 1 ≤ nOver := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    have h := (hmin r).trans_lt (G.degree_lt_card_verts r)
    exact_mod_cast (show k+1 ≤ Fintype.card V by omega)
  change ∃ C, IsConnectedDominating G C ∧ _ ≤ (D.card : ℝ) + c D + min (c D : ℝ) nOver
  induction D using (measure c).wf.induction with
  | h D ih =>
    by_cases hD : (G.induce (D : Set V)).Connected
    · have h1 : c D = 1 := card_connectedComponent_eq_one_iff.mpr hD
      exact ⟨D, ⟨hD, hdom⟩, by rw [h1, Nat.cast_one, min_eq_left hnOver]; linarith⟩
    · have step {x y : V} (hlt : c (insert x (insert y D)) < c D)
          (hsmall : x = y ∨ (c D : ℝ) ≤ nOver) :
          ∃ C, IsConnectedDominating G C ∧
            (C.card : ℝ) + 2 ≤ (D.card : ℝ) + c D + min (c D : ℝ) nOver := by
        let E := insert x (insert y D)
        have hDE : D ⊆ E := fun _ hw => mem_insert_of_mem (mem_insert_of_mem hw)
        have hdE (w : V) : w ∈ E ∨ ∃ v ∈ E, G.Adj v w := by
          rcases hdom w with h | ⟨v,hv,ha⟩
          · exact .inl (hDE h)
          · exact .inr ⟨v,hDE hv,ha⟩
        obtain ⟨C,hC,hcost⟩ := ih E hlt hdE
        refine ⟨C,hC,hcost.trans ?_⟩
        have hcmp : (c E : ℝ) + 1 ≤ c D := by exact_mod_cast hlt
        have hcards : (E.card : ℝ) ≤ (D.card : ℝ) + 2 := by
          exact_mod_cast ((card_insert_le x (insert y D)).trans (Nat.add_le_add_right (card_insert_le ..) 1))
        rcases hsmall with he | hsmall
        · have he' : E = insert y D := by simp [E,he]
          have hcards' : (E.card : ℝ) ≤ (D.card : ℝ) + 1 := by
            rw [he']
            exact_mod_cast card_insert_le y D
          have hmono := min_le_min_right nOver (show (c E : ℝ) ≤ c D by linarith)
          linarith only [hcmp,hcards',hmono]
        · have hs : (c E : ℝ) ≤ nOver := (by linarith : (c E : ℝ) ≤ c D).trans hsmall
          rw [min_eq_left hs, min_eq_left hsmall]
          linarith only [hcmp,hcards]
      by_cases hsmall : (c D : ℝ) ≤ nOver
      · obtain ⟨x,y,hxy,u,v,hu,hv,hsep⟩ := exists_merge_along_edge G hc hdom hD
        exact step (merge_along G hu hv (.inr hxy) hsep) (.inr hsmall)
      · have hlarge : Fintype.card V < (k+1) * c D := by
          have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < k+1)).mp (lt_of_not_ge hsmall)
          exact_mod_cast (by simpa only [mul_comm] using h : (Fintype.card V : ℝ) < (k+1) * c D)
        obtain ⟨x,_,u,v,hu,hv,hsep⟩ :=
          exists_adjacent_to_two_components G (D : Set V) hmin hlarge
        exact step (merge_along G (.inr hu) (.inr hv) (.inl rfl) hsep) (.inl rfl)

end ManyLeaves.Literature.Alon
