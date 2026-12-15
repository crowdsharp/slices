import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under si/b152-sigma-over-totient-n840/ (exclude .lake/) -/


namespace SharpBounds

/-- Divisor-to-Totient Ratio σ(840)/φ(840) (n = 840). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ d ∈ Nat.divisors 840, d : ℕ) : ℝ) / (Nat.totient 840 : ℝ)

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

theorem target_bound : target_pred (15) := by
  unfold target_pred
  rw [← ArithmeticFunction.sigma_one_apply, exact_sigma, exact_totient]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
