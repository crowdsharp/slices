/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w10_jordan_j3_n_vs_val/ -/

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Modulus n vs. Jordan Third Totient J₃(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  6 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({6, 12, 18} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius d : ℤ) * ((n / d : ℕ) : ℤ) ^ 3) : ℝ)

theorem target_point : pareto_pred 18 4914 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 18, by simp, by norm_num, ?_⟩
  have h : (∑ d ∈ Nat.divisors 18, (ArithmeticFunction.moebius d : ℤ) *
      ((18 / d : ℕ) : ℤ) ^ 3) = 4914 := by decide +kernel
  simp only [← Int.cast_pow, ← Int.cast_mul, ← Int.cast_sum, h]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
