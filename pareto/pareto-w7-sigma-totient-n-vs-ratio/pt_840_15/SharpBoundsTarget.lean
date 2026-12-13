import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Finset.Insert

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w7-sigma-totient-n-vs-ratio`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Integer n vs. Ratio σ(n)/φ(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  60 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({60, 240, 840} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ d ∈ Nat.divisors n, d : ℕ) : ℝ) / (Nat.totient n : ℝ)

private theorem exact_sigma : ArithmeticFunction.sigma 1 840 = 2880 := by
  suffices h : ArithmeticFunction.sigma 1 ((2 : ℕ) ^ 3 * ((3 : ℕ) ^ 1 * ((5 : ℕ) ^ 1 * ((7 : ℕ) ^ 1)))) = 2880 by
    exact (congrArg (fun k : ℕ => ArithmeticFunction.sigma 1 k) (show 840 = ((2 : ℕ) ^ 3 * ((3 : ℕ) ^ 1 * ((5 : ℕ) ^ 1 * ((7 : ℕ) ^ 1)))) by norm_num)).trans h
  rw [
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime ((2 : ℕ) ^ 3) ((3 : ℕ) ^ 1 * ((5 : ℕ) ^ 1 * ((7 : ℕ) ^ 1))) by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime ((3 : ℕ) ^ 1) ((5 : ℕ) ^ 1 * ((7 : ℕ) ^ 1)) by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime ((5 : ℕ) ^ 1) ((7 : ℕ) ^ 1) by decide),
    ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (show Nat.Prime 2 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (show Nat.Prime 7 by norm_num)]
  norm_num [Finset.sum_range_succ]

private theorem exact_totient : Nat.totient 840 = 192 := by
  suffices h : Nat.totient ((2 : ℕ) ^ 3 * ((3 : ℕ) ^ 1 * ((5 : ℕ) ^ 1 * ((7 : ℕ) ^ 1)))) = 192 by
    exact (congrArg (fun k : ℕ => Nat.totient k) (show 840 = ((2 : ℕ) ^ 3 * ((3 : ℕ) ^ 1 * ((5 : ℕ) ^ 1 * ((7 : ℕ) ^ 1)))) by norm_num)).trans h
  rw [
    Nat.totient_mul (show Nat.Coprime ((2 : ℕ) ^ 3) ((3 : ℕ) ^ 1 * ((5 : ℕ) ^ 1 * ((7 : ℕ) ^ 1))) by decide),
    Nat.totient_mul (show Nat.Coprime ((3 : ℕ) ^ 1) ((5 : ℕ) ^ 1 * ((7 : ℕ) ^ 1)) by decide),
    Nat.totient_mul (show Nat.Coprime ((5 : ℕ) ^ 1) ((7 : ℕ) ^ 1) by decide),
    Nat.totient_prime_pow (show Nat.Prime 2 by norm_num) (show 0 < 3 by norm_num),
    Nat.totient_prime_pow (show Nat.Prime 3 by norm_num) (show 0 < 1 by norm_num),
    Nat.totient_prime_pow (show Nat.Prime 5 by norm_num) (show 0 < 1 by norm_num),
    Nat.totient_prime_pow (show Nat.Prime 7 by norm_num) (show 0 < 1 by norm_num)]
  norm_num

theorem target_point : pareto_pred (840) (15) := by
  refine ⟨by norm_num, by norm_num, 840, by decide, by norm_num, ?_⟩
  rw [← ArithmeticFunction.sigma_one_apply, exact_sigma, exact_totient]
  norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
