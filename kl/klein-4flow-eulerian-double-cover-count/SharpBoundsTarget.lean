import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Nowhere-Zero ℤ₂×ℤ₂ 4-Flow Eulerian Double-Cover List Size (K ≤ C Subgraphs) (`klein-4flow-eulerian-double-cover-count`):
    Exact sharp count C = 3 of Eulerian subgraphs needed to double-cover any nowhere-zero Z_2 x Z_2 4-flow. -/
def Klein4flowEulerianDoubleCoverCountBound (C : ℝ) : Prop :=
  ∀ (m : ℕ) (φ₁ φ₂ : Fin m → Bool),
    1 ≤ m →
    (∀ e : Fin m, φ₁ e = true ∨ φ₂ e = true) →
    (∃ e : Fin m, φ₁ e ≠ φ₂ e) →
    ∃ (K : ℕ) (cover : Fin K → Fin m → Bool),
      (K : ℝ) ≤ C ∧
      (∀ r : Fin K,
        (∀ e : Fin m, cover r e = false) ∨
        (∀ e : Fin m, cover r e = φ₁ e) ∨
        (∀ e : Fin m, cover r e = φ₂ e) ∨
        (∀ e : Fin m, cover r e = xor (φ₁ e) (φ₂ e))) ∧
      (∀ e : Fin m, ((Finset.univ.filter (fun r : Fin K => cover r e = true)).card) = 2)

end SharpBounds

namespace SharpBounds
private def parityRow (i : Fin 3) (a b : Bool) : Bool :=
  if i=0 then a else if i=1 then b else xor a b
private theorem twice : ∀ a b : Bool, a=true ∨ b=true →
    (Finset.univ.filter (fun i : Fin 3 => parityRow i a b=true)).card=2 := by decide

theorem target_bound : Klein4flowEulerianDoubleCoverCountBound (3) := by
  intro m a b hm nz hd
  refine ⟨3,fun r e => parityRow r (a e) (b e),by simp,?_,fun e => twice _ _ (nz e)⟩
  intro r
  fin_cases r
  · exact Or.inr (Or.inl (fun _ => rfl))
  · exact Or.inr (Or.inr (Or.inl (fun _ => rfl)))
  · exact Or.inr (Or.inr (Or.inr (fun _ => rfl)))
end SharpBounds

#print axioms SharpBounds.target_bound
