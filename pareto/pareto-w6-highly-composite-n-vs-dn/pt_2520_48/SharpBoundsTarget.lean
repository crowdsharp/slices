/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w6_highly_composite_n_vs_dn/ -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Champion n vs. Divisor Count d(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  60 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({60, 360, 2520} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ (((Nat.divisors n).card : ℕ) : ℝ)

private theorem divisor_count_prime_power (p e : ℕ) (hp : p.Prime) :
    (Nat.divisors (p ^ e)).card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

theorem target_point : pareto_pred 2520 48 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 2520, by simp, by norm_num, ?_⟩
  have h : (Nat.divisors 2520).card = 48 := by
    rw [show (2520 : ℕ) = 2 ^ 3 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1))) from rfl]
    rw [Nat.Coprime.card_divisors_mul (m := 2 ^ 3)
      (n := 3 ^ 2 * (5 ^ 1 * (7 ^ 1))) (by decide)]
    rw [Nat.Coprime.card_divisors_mul (m := 3 ^ 2)
      (n := 5 ^ 1 * (7 ^ 1)) (by decide)]
    rw [Nat.Coprime.card_divisors_mul (m := 5 ^ 1)
      (n := 7 ^ 1) (by decide)]
    simp only [divisor_count_prime_power 2 3 (by decide),
      divisor_count_prime_power 3 2 (by decide),
      divisor_count_prime_power 5 1 (by decide),
      divisor_count_prime_power 7 1 (by decide)] <;> norm_num
  rw [h]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
