import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace SharpBounds

/-- Airtight Mathlib-bound spec: any positive Pell unit `(t, u)` of `ℚ(√D)` (`t² - D u² = ±4`,
    `u ≥ 1`, `D ≥ 5`) has regulator `log((t + u √D)/2) ≥ C * log((√(D - 4) + √D)/2)` (`C = 1`). -/
def B24GaussClassDirichletFormulaRealBound (C : ℝ) : Prop :=
  ∀ D t u : ℕ, 5 ≤ D → 1 ≤ u →
    ((t : ℤ) ^ 2 - (D : ℤ) * (u : ℤ) ^ 2 = 4 ∨ (t : ℤ) ^ 2 - (D : ℤ) * (u : ℤ) ^ 2 = -4) →
    C * Real.log ((Real.sqrt ((D : ℝ) - 4) + Real.sqrt (D : ℝ)) / 2) ≤
      Real.log (((t : ℝ) + (u : ℝ) * Real.sqrt (D : ℝ)) / 2)

end SharpBounds

namespace SharpBounds

theorem target_bound : B24GaussClassDirichletFormulaRealBound (1 : ℝ) := by
  intro D t u hD hu h
  have hD' : (5 : ℝ) ≤ D := by exact_mod_cast hD
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hu₂ : (1 : ℝ) ≤ (u : ℝ)^2 := by nlinarith
  have ht₀ : (0 : ℝ) ≤ t := by positivity
  have hmul := mul_le_mul_of_nonneg_left hu₂ (show (0 : ℝ) ≤ D by positivity)
  have ht : Real.sqrt ((D : ℝ)-4) ≤ t := by
    apply Real.sqrt_le_iff.2 ⟨ht₀,?_⟩
    rcases h with h | h
    · have hh : (t:ℝ)^2 - (D:ℝ)*(u:ℝ)^2 = 4 := by exact_mod_cast h
      nlinarith only [hmul,hh]
    · have hh : (t:ℝ)^2 - (D:ℝ)*(u:ℝ)^2 = -4 := by exact_mod_cast h
      nlinarith only [hmul,hh]
  have hp : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hm := mul_le_mul_of_nonneg_right hu' hp.le
  rw [one_mul] at hm
  rw [one_mul]
  exact Real.log_le_log (by positivity) (by linarith)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
