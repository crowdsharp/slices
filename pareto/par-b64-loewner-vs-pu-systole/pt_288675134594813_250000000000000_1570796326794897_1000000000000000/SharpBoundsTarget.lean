import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Systolic Ratio Frontier: Torus Loewner c₁ vs. ℝP² Pu c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧
  (∀ x y : ℝ, -((1 : ℝ)/2) ≤ x → x ≤ (1 : ℝ)/2 → 1 ≤ x^2 + y^2 → 0 < y → 1 / y ≤ c1) ∧
  (∀ r : ℝ, 0 < r → (Real.pi * r) ^ 2 / (2 * Real.pi * r ^ 2) ≤ c2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point :
    pareto_pred (288675134594813/250000000000000 : ℝ) (1570796326794897/1000000000000000 : ℝ) := by
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro x y hx₁ hx₂ hxy hy
    let q : ℝ := 288675134594813/250000000000000
    have hx : x^2 ≤ (1/4:ℝ) := by
      nlinarith only [mul_nonneg (show 0 ≤ x+1/2 by linarith) (sub_nonneg.mpr hx₂)]
    have hy₂ : (3/4:ℝ) ≤ y^2 := by linarith only [hx,hxy]
    have hq : (0:ℝ) ≤ q := by norm_num [q]
    apply (div_le_iff₀ hy).mpr
    change 1 ≤ q*y
    apply (sq_le_sq₀ zero_le_one (mul_nonneg hq hy.le)).mp
    rw [mul_pow]
    have hsq := mul_le_mul_of_nonneg_left hy₂ (sq_nonneg q)
    norm_num [q] at hsq ⊢
    linarith only [hsq]
  · intro r hr
    calc
      _ = Real.pi/2 := by
        field_simp [hr.ne',Real.pi_pos.ne']
        <;> ring
      _ ≤ _ := by linarith only [Real.pi_lt_d20]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
