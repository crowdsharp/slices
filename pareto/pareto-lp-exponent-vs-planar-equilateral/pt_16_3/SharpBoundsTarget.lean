import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Planar ℓ_p² Norm Exponent p ≥ 1 vs. Maximum Equilateral Configuration Cardinality e(ℓ_p²) (`pareto-lp-exponent-vs-planar-equilateral`):
    2D planar l_p norm exponent p vs. certified equilateral point-set cardinality m. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 2 ≤ y ∧
  ∃ (p : ℝ) (m : ℕ) (pts : Fin m → Fin 2 → ℝ),
    x ≤ p ∧ 2 ≤ m ∧ y ≤ (m : ℝ) ∧
    ∀ i j : Fin m, i ≠ j →
      (|pts i 0 - pts j 0| ^ p) + (|pts i 1 - pts j 1| ^ p) = 1

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (16) (3) := by
  let a : ℝ := (1-(1/2:ℝ)^16)^(1/16:ℝ)
  have ha : 0≤a := Real.rpow_nonneg (by norm_num) _
  have he : a^(16:ℝ) = 1-(1/2:ℝ)^16 := by
    dsimp [a]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  let p (i : Fin 3) (j : Fin 2) : ℝ :=
    if i=0 then 0 else if i=1 then (if j=0 then 1 else 0) else (if j=0 then 1/2 else a)
  refine ⟨by norm_num,by norm_num,16,3,p,by norm_num,by norm_num,by norm_num,?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [p,abs_of_nonneg ha,he] at *
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
