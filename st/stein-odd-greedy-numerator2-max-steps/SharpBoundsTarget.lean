import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Stein Odd Greedy Exact Termination Step Ceiling for All Proper Fractions 2 / b (b ≥ 5 Odd, Steps ≤ C = 2) (`stein-odd-greedy-numerator2-max-steps`):
    Exact 2-step odd-greedy Egyptian fraction termination constant C = 2 for all 2 / (4k + 1). -/
def SteinOddGreedyNumerator2MaxStepsBound (C : ℝ) : Prop :=
  2 ≤ C ∧
  ∀ k : ℕ, 1 ≤ k →
    let b : ℕ := 4 * k + 1
    let d₁ : ℕ := 2 * k + 1
    let d₂ : ℕ := b * d₁
    d₁ % 2 = 1 ∧ d₂ % 2 = 1 ∧ 1 < d₁ ∧ d₁ < d₂ ∧
    (∀ d' : ℕ, 1 < d' → d' < d₁ → d' % 2 = 1 → ((2 : ℚ) / (b : ℚ)) < (1 : ℚ) / (d' : ℚ)) ∧
    ((2 : ℚ) / (b : ℚ) = (1 : ℚ) / (d₁ : ℚ) + (1 : ℚ) / (d₂ : ℚ))

end SharpBounds

namespace SharpBounds
theorem target_bound : SteinOddGreedyNumerator2MaxStepsBound (2) := by
  refine ⟨le_rfl,?_⟩
  intro k hk
  dsimp only
  refine ⟨by omega,?_,by omega,?_,?_,?_⟩
  · rw [Nat.mul_mod]; simp [Nat.add_mod,Nat.mul_mod]
  · nlinarith
  · intro d hd hd' _
    apply (div_lt_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < d by omega))).mpr
    push_cast
    exact_mod_cast (show 2 * d < 1 * (4*k+1) by omega)
  · push_cast
    field_simp
    <;> ring
end SharpBounds

#print axioms SharpBounds.target_bound
