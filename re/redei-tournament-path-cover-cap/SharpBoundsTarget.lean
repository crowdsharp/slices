import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.Perm.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Rédei Finite Tournament Minimum Directed Path-Cover Number (π(T) ≤ C = 1) (`redei-tournament-path-cover-cap`):
    Exact sharp path-cover bound C = 1 for all finite tournaments. -/
def RedeiTournamentPathCoverCapBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (n : ℕ) (arc : Fin (n + 1) → Fin (n + 1) → Bool),
    (∀ u v : Fin (n + 1), u ≠ v → arc u v = true ∨ arc v u = true) →
    ∃ p : Equiv.Perm (Fin (n + 1)),
      (1 : ℝ) ≤ C ∧ ∀ j : Fin n, arc (p j.castSucc) (p j.succ) = true

end SharpBounds

namespace SharpBounds
private def place {V : Type} (r : V → V → Bool) (a : V) : List V → List V
  | [] => [a]
  | b::t => if r a b then a::b::t else b::place r a t

private def pathOK {V : Type} (r : V → V → Bool) : List V → Prop
  | [] => True
  | [_] => True
  | a::b::t => r a b=true ∧ pathOK r (b::t)

private theorem placePerm {V : Type} (r : V → V → Bool) (a : V) (xs : List V) :
    (place r a xs).Perm (a::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b t ih =>
    unfold place
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap _ _ _)

private theorem insertOK {V : Type} {r : V → V → Bool} (total : ∀ a b, a≠b → r a b=true ∨ r b a=true)
    (a : V) : ∀ xs : List V, a∉xs → pathOK r xs → pathOK r (place r a xs) := by
  intro xs
  induction xs with
  | nil => intro _ _; trivial
  | cons b t ih =>
    intro fresh ok
    have ab : a≠b := fun h => fresh (List.mem_cons.mpr (.inl h))
    have atail : a∉t := fun h => fresh (List.mem_cons.mpr (.inr h))
    by_cases forward : r a b=true
    · simpa only [place,forward,if_true,pathOK] using And.intro forward ok
    · have back := (total _ _ ab).resolve_left forward
      cases t with
      | nil => simpa [place,forward,pathOK,back]
      | cons c t =>
        have old : r b c=true ∧ pathOK r (c::t) := ok
        have ins := ih atail old.2
        by_cases ac : r a c=true
        · simpa [place,forward,ac,pathOK] using And.intro back (And.intro ac old.2)
        · simp [place,ac] at ins
          simpa [place,forward,ac,pathOK] using And.intro old.1 ins

private def tourList {V : Type} (r : V → V → Bool) : List V → List V
  | [] => []
  | a::t => place r a (tourList r t)

private theorem tourPerm {V : Type} (r : V → V → Bool) (xs : List V) : (tourList r xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a t ih => exact (placePerm r a _).trans (ih.cons a)

private theorem tourOK {V : Type} {r : V → V → Bool} (h : ∀ a b, a≠b → r a b=true ∨ r b a=true)
    (xs : List V) (nodup : xs.Nodup) : pathOK r (tourList r xs) := by
  induction xs with
  | nil => trivial
  | cons a t ih =>
    have nd := List.nodup_cons.mp nodup
    apply insertOK h
    · exact fun ha => nd.1 ((tourPerm r t).mem_iff.mp ha)
    · exact ih nd.2

private theorem adj {V : Type} {r : V → V → Bool} (xs : List V) (ok : pathOK r xs)
    (i : ℕ) (hi : i+1<xs.length) : r xs[i] xs[i+1]=true := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b t =>
      have sub : r a b=true ∧ pathOK r (b::t) := ok
      cases i with
      | zero => exact sub.1
      | succ i => exact ih sub.2 i (by simp at hi ⊢; omega)

private theorem hamilton (n : ℕ) (arc : Fin (n+1) → Fin (n+1) → Bool)
    (total : ∀ a b, a≠b → arc a b=true ∨ arc b a=true) :
    ∃ p : Equiv.Perm (Fin (n+1)), ∀ j : Fin n, arc (p j.castSucc) (p j.succ)=true := by
  let xs := tourList arc (List.finRange (n+1))
  have perm := tourPerm arc (List.finRange (n+1))
  have len : xs.length=n+1 := by simpa [xs] using perm.length_eq
  have ok : pathOK arc xs := tourOK total _ (List.nodup_finRange _)
  let f (i : Fin (n+1)) := xs[i.val]'(by rw [len];exact i.isLt)
  have onto : Function.Surjective f := by
    intro a
    have ha : a∈xs := perm.mem_iff.mpr (List.mem_finRange a)
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨i,by rwa [←len]⟩,e⟩
  exact ⟨Equiv.ofBijective f onto.bijective_of_finite,fun j => adj xs ok j.val (by rw [len];omega)⟩
theorem target_bound : RedeiTournamentPathCoverCapBound (1) := by
  refine ⟨le_rfl,?_⟩
  intro n arc total
  obtain ⟨p,h⟩ := hamilton n arc total
  exact ⟨p,le_rfl,h⟩
end SharpBounds

#print axioms SharpBounds.target_bound
