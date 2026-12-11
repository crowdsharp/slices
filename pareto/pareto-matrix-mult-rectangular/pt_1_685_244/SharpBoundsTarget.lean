import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Rectangular Matrix Multiplication Frontier (α, ω(1, α, 1)) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ 2 ≤ y ∧ ∃ (n p r : ℕ) (U : Fin r → Matrix (Fin n) (Fin p) ℚ) (V : Fin r → Matrix (Fin p) (Fin n) ℚ) (W : Fin r → Matrix (Fin n) (Fin n) ℚ), 2 ≤ n ∧ 1 ≤ p ∧ x ≤ Real.log (p : ℝ) / Real.log (n : ℝ) ∧ Real.log (r : ℝ) / Real.log (n : ℝ) ≤ y ∧ ∀ (A : Matrix (Fin n) (Fin p) ℚ) (B : Matrix (Fin p) (Fin n) ℚ) (i k : Fin n), (A * B) i k = ∑ t : Fin r, (∑ a, ∑ b, U t a b * A a b) * (∑ b, ∑ c, V t b c * B b c) * W t i k

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private def leftForms : Fin 7 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1,0;0,1], !![0,0;1,1], !![1,0;0,0], !![0,0;0,1],
    !![1,1;0,0], !![-1,0;1,0], !![0,1;0,-1]]

private def rightForms : Fin 7 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1,0;0,1], !![1,0;0,0], !![0,1;0,-1], !![-1,0;1,0],
    !![0,0;0,1], !![1,1;0,0], !![0,0;1,1]]

private def outputForms : Fin 7 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1,0;0,1], !![0,0;1,-1], !![0,1;0,1], !![1,0;1,0],
    !![-1,1;0,0], !![0,0;0,1], !![1,0;0,0]]

theorem target_point : pareto_pred (1 : ℝ) (685/244 : ℝ) := by
  refine ⟨by norm_num, by norm_num, 2, 2, 7, leftForms, rightForms, outputForms,
    le_rfl, by norm_num, ?_, ?_, ?_⟩
  · norm_num only [Nat.cast_ofNat]
    rw [div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))]
  · norm_num only [Nat.cast_ofNat]
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
    have hpow : (7 : ℝ)^244 ≤ (2 : ℝ)^685 := by
      exact_mod_cast (by decide +kernel : (7 : ℕ)^244 ≤ (2 : ℕ)^685)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  · intro A B i k
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, leftForms, rightForms, outputForms] <;>
      ring


end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
