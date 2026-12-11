import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Real Tight-Frame Redundancy Ratio N / d vs. Minimum Achievable Squared Coherence μ² (`pareto-frame-redundancy-vs-welch-coherence`):
    2D frame redundancy N/d vs. squared coherence μ² constructive Pareto frontier over unit vectors in ℝ^d (1 ≤ d < N ≤ 16). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 < x ∧ 0 ≤ y ∧
  ∃ (d N : ℕ) (v : Fin N → Fin d → ℝ),
    1 ≤ d ∧ d < N ∧ N ≤ 16 ∧
    x ≤ (N : ℝ) / (d : ℝ) ∧
    (∀ i : Fin N, ∑ a : Fin d, (v i a) ^ 2 = 1) ∧
    (∀ i j : Fin N, i ≠ j → (∑ a : Fin d, v i a * v j a) ^ 2 ≤ y)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3) (1/4) := by
  let a : Fin 12 → Fin 4 → ℤ := ![![2,0,0,0],![0,2,0,0],![0,0,2,0],![0,0,0,2],![1,1,1,1],![1,1,1,-1],![1,1,-1,1],![1,1,-1,-1],![1,-1,1,1],![1,-1,1,-1],![1,-1,-1,1],![1,-1,-1,-1]]
  have unit : ∀ i, (∑ k,(a i k)^2)=4 := by decide
  have coh : ∀ i j, i≠j → (∑ k,a i k*a j k)^2≤4 := by
    set_option maxRecDepth 8192 in decide
  let v (i : Fin 12) (k : Fin 4) : ℝ := (a i k:ℝ)/2
  refine ⟨by norm_num,by norm_num,4,12,v,by decide,by decide,by decide,by norm_num,?_,?_⟩
  · intro i
    have b : (∑ k,(a i k:ℝ)^2)=4 := by exact_mod_cast unit i
    simp only [v,div_pow,← Finset.sum_div,b]
    norm_num
  · intro i j ne
    have b : (∑ k,(a i k:ℝ)*(a j k:ℝ))^2≤4 := by exact_mod_cast coh i j ne
    simp only [v,div_mul_div_comm,← Finset.sum_div,div_pow]
    linarith
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
