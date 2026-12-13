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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under jo/b142-jordan-j2-n21/ (exclude .lake/) -/


namespace SharpBounds

/-- Jordan Second Totient J₂(21) (n = 21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ d ∈ Nat.divisors 21, (ArithmeticFunction.moebius d : ℤ) * ((21 / d : ℕ) : ℤ) ^ 2) : ℝ)

private theorem mu_3 : ArithmeticFunction.moebius 3 = -1 := by
  suffices h : ArithmeticFunction.moebius ((3 : ℕ) ^ 1) = -1 by
    exact (congrArg ArithmeticFunction.moebius (show 3 = ((3 : ℕ) ^ 1) by norm_num)).trans h
  rw [ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 3 by norm_num) (show 1 ≠ 0 by decide)]
  norm_num

private theorem mu_7 : ArithmeticFunction.moebius 7 = -1 := by
  suffices h : ArithmeticFunction.moebius ((7 : ℕ) ^ 1) = -1 by
    exact (congrArg ArithmeticFunction.moebius (show 7 = ((7 : ℕ) ^ 1) by norm_num)).trans h
  rw [ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 7 by norm_num) (show 1 ≠ 0 by decide)]
  norm_num

private theorem mu_21 : ArithmeticFunction.moebius 21 = 1 := by
  suffices h : ArithmeticFunction.moebius ((3 : ℕ) ^ 1 * ((7 : ℕ) ^ 1)) = 1 by
    exact (congrArg ArithmeticFunction.moebius (show 21 = ((3 : ℕ) ^ 1 * ((7 : ℕ) ^ 1)) by norm_num)).trans h
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime ((3 : ℕ) ^ 1) ((7 : ℕ) ^ 1) by decide),
    ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 3 by norm_num) (show 1 ≠ 0 by decide),
    ArithmeticFunction.moebius_apply_prime_pow (show Nat.Prime 7 by norm_num) (show 1 ≠ 0 by decide)]
  norm_num

private theorem jordan_exact : ((∑ d ∈ Nat.divisors 21, (ArithmeticFunction.moebius d : ℤ) * ((21 / d : ℕ) : ℤ) ^ 2) : ℝ) = 384 := by
  have hd : Nat.divisors 21 = ({1, 3, 7, 21} : Finset ℕ) := by decide
  rw [hd]
  norm_num [Finset.sum_insert, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, mu_3, mu_7, mu_21]

theorem target_bound : target_pred (384) := by
  unfold target_pred
  rw [jordan_exact]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
