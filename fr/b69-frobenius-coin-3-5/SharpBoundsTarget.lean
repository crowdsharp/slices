/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fr/b69-frobenius-coin-3-5/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Frobenius Coin Problem `g(3, 5) = 7`: `7` is not representable as `3*x + 5*y`, and `7 ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ g : ℕ, (∀ x y : ℕ, 3 * x + 5 * y ≠ g) ∧ (∀ n : ℕ, g < n → ∃ x y : ℕ, 3 * x + 5 * y = n) ∧ C ≤ (g : ℝ)

private theorem base_cases :
    (∃ x y : ℕ, 3 * x + 5 * y = 8) ∧
    (∃ x y : ℕ, 3 * x + 5 * y = 9) ∧
    (∃ x y : ℕ, 3 * x + 5 * y = 10) :=
  ⟨⟨1, 1, rfl⟩, ⟨3, 0, rfl⟩, ⟨0, 2, rfl⟩⟩

theorem target_bound : target_pred 7 := by
  refine ⟨7, by intro x y; omega, ?_, by norm_num⟩
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 11
    · have he : n = 8 ∨ n = 9 ∨ n = 10 := by omega
      rcases he with rfl | rfl | rfl
      · exact base_cases.1
      · exact base_cases.2.1
      · exact base_cases.2.2
    · obtain ⟨x, y, hy⟩ := ih (n - 3) (by omega) (by omega)
      exact ⟨x + 1, y, by omega⟩

#print axioms target_bound

end SharpBounds
