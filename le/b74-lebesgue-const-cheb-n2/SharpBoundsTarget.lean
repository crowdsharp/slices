/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b74-lebesgue-const-cheb-n2/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private theorem sqrtTwo_reciprocal :
    0 < Real.sqrt 2 ∧ 0 ≤ 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 ≤ 1 ∧
      2 / Real.sqrt 2 = Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨hs, by positivity, ?_, (div_eq_iff (ne_of_gt hs)).2 hsq.symm⟩
  rw [div_le_iff₀ hs, one_mul]
  nlinarith [sq_nonneg (Real.sqrt 2 - 1)]

namespace SharpBounds

/-- Lebesgue constant for 2 Chebyshev nodes `±1/√2` on `[-1, 1]`: `|L₀(x)| + |L₁(x)| ≤ C` (`√2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
    |(x + 1 / Real.sqrt 2) / Real.sqrt 2| + |(x - 1 / Real.sqrt 2) / Real.sqrt 2| ≤ C

theorem target_bound : target_pred 1.4142135623730950488017 := by
  intro x hL hU
  obtain ⟨hs, ha, hb, he⟩ := sqrtTwo_reciprocal
  have hn : |x + 1 / Real.sqrt 2| + |x - 1 / Real.sqrt 2| ≤ 2 := by
    by_cases h₁ : 0 ≤ x + 1 / Real.sqrt 2 <;>
      by_cases h₂ : 0 ≤ x - 1 / Real.sqrt 2
    · rw [abs_of_nonneg h₁, abs_of_nonneg h₂]; linarith
    · rw [abs_of_nonneg h₁, abs_of_neg (lt_of_not_ge h₂)]; linarith
    · rw [abs_of_neg (lt_of_not_ge h₁), abs_of_nonneg h₂]; linarith
    · rw [abs_of_neg (lt_of_not_ge h₁), abs_of_neg (lt_of_not_ge h₂)]; linarith
  rw [abs_div, abs_div, abs_of_pos hs, ← add_div]
  calc
    _ ≤ 2 / Real.sqrt 2 := div_le_div_of_nonneg_right hn hs.le
    _ = Real.sqrt 2 := he
    _ ≤ _ := (Real.sqrt_le_iff).2 (by constructor <;> norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
