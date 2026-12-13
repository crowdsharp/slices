import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under jo/b142-jordan-j2-n18/ (exclude .lake/) -/


namespace SharpBounds

/-- Jordan Second Totient J₂(18) (n = 18). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ d ∈ Nat.divisors 18, (ArithmeticFunction.moebius d : ℤ) * ((18 / d : ℕ) : ℤ) ^ 2) : ℝ)

private theorem mu_2 : ArithmeticFunction.moebius 2 = -1 := by
  suffices h : ArithmeticFunction.moebius ((2 : ℕ) ^ 1) = -1 by
    exact (congrArg ArithmeticFunction.moebius (show 2 = ((2 : ℕ) ^ 1) by norm_num)).trans h
  rw [ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 2 by norm_num) (show 1 ≠ 0 by decide)]
  norm_num

private theorem mu_3 : ArithmeticFunction.moebius 3 = -1 := by
  suffices h : ArithmeticFunction.moebius ((3 : ℕ) ^ 1) = -1 by
    exact (congrArg ArithmeticFunction.moebius (show 3 = ((3 : ℕ) ^ 1) by norm_num)).trans h
  rw [ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 3 by norm_num) (show 1 ≠ 0 by decide)]
  norm_num

private theorem mu_6 : ArithmeticFunction.moebius 6 = 1 := by
  suffices h : ArithmeticFunction.moebius ((2 : ℕ) ^ 1 * ((3 : ℕ) ^ 1)) = 1 by
    exact (congrArg ArithmeticFunction.moebius (show 6 = ((2 : ℕ) ^ 1 * ((3 : ℕ) ^ 1)) by norm_num)).trans h
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime ((2 : ℕ) ^ 1) ((3 : ℕ) ^ 1) by decide),
    ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 2 by norm_num) (show 1 ≠ 0 by decide),
    ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 3 by norm_num) (show 1 ≠ 0 by decide)]
  norm_num

private theorem mu_9 : ArithmeticFunction.moebius 9 = 0 := by
  suffices h : ArithmeticFunction.moebius ((3 : ℕ) ^ 2) = 0 by
    exact (congrArg ArithmeticFunction.moebius (show 9 = ((3 : ℕ) ^ 2) by norm_num)).trans h
  rw [ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 3 by norm_num) (show 2 ≠ 0 by decide)]
  norm_num

private theorem mu_18 : ArithmeticFunction.moebius 18 = 0 := by
  suffices h : ArithmeticFunction.moebius ((2 : ℕ) ^ 1 * ((3 : ℕ) ^ 2)) = 0 by
    exact (congrArg ArithmeticFunction.moebius (show 18 = ((2 : ℕ) ^ 1 * ((3 : ℕ) ^ 2)) by norm_num)).trans h
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime ((2 : ℕ) ^ 1) ((3 : ℕ) ^ 2) by decide),
    ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 2 by norm_num) (show 1 ≠ 0 by decide),
    ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 3 by norm_num) (show 2 ≠ 0 by decide)]
  norm_num

private theorem jordan_exact : ((∑ d ∈ Nat.divisors 18, (ArithmeticFunction.moebius d : ℤ) * ((18 / d : ℕ) : ℤ) ^ 2) : ℝ) = 216 := by
  have hd : Nat.divisors 18 = ({1, 2, 3, 6, 9, 18} : Finset ℕ) := by decide
  rw [hd]
  norm_num [Finset.sum_insert, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, mu_2, mu_3, mu_6, mu_9, mu_18]

theorem target_bound : target_pred (216) := by
  unfold target_pred
  rw [jordan_exact]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
