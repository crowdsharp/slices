import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Tammes Spherical Code Frontier on S²: Points N vs. Max Inner Product -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ y < 1 ∧ ∃ (N : ℕ) (v : Fin N → Fin 3 → ℝ), 2 ≤ N ∧ x ≤ (N : ℝ) ∧ (∀ i, (∑ k, (v i k) ^ 2) = 1) ∧ (∀ i j, i ≠ j → (∑ k, v i k * v j k) ≤ y)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (8) (65301/250000) := by
  let a : ℝ := 65301/250000
  let R := Real.sqrt (1-a)
  let S := Real.sqrt ((1-a)/2)
  let Z := Real.sqrt a
  have ha : 0 ≤ a := by norm_num [a]
  have ha' : a ≤ 1 := by norm_num [a]
  have hR : R^2 = 1-a := Real.sq_sqrt (sub_nonneg.mpr ha')
  have hS : S^2 = (1-a)/2 := Real.sq_sqrt (by linarith)
  have hZ : Z^2 = a := Real.sq_sqrt ha
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  have hRS₀ : 0 ≤ R*S := mul_nonneg hr hs
  have hRS : R*S ≤ 2*a := by
    apply (sq_le_sq₀ hRS₀ (by positivity)).mp
    rw [mul_pow,hR,hS]
    norm_num [a]
  let v : Fin 8 → Fin 3 → ℝ :=
    ![![R,0,Z],![0,R,Z],![-R,0,Z],![0,-R,Z],
      ![S,S,-Z],![-S,S,-Z],![-S,-S,-Z],![S,-S,-Z]]
  refine ⟨by norm_num,by norm_num,8,v,by decide,by norm_num,?_ ,?_⟩
  · intro i
    fin_cases i <;> norm_num [v,Fin.sum_univ_three,hR,hS,hZ] <;> ring
  · intro i j h
    change (∑ k, v i k*v j k) ≤ a
    dsimp [a] at hR hS hZ hRS ⊢
    fin_cases i <;> fin_cases j <;> (try contradiction) <;>
      norm_num [v,Fin.sum_univ_three] <;>
      nlinarith only [ha,ha',hR,hS,hZ,hRS₀,hRS,sq_nonneg R,sq_nonneg S]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
