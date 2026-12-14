import RobinLagariasRhDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith.Frontend

open scoped Classical

namespace RobinLagariasRhDag.PrimePowerRobinEliminator

open RobinLagariasRhDag.Specs
open scoped BigOperators

private theorem geometric_lt {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), p^i) < 2*p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hPow : 2*p^k ≤ p^(k+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hp
    omega

private theorem exp_one_pow_lt (j : ℕ) : Real.exp j < (11/4 : ℝ)^j ∨ j = 0 := by
  by_cases hj : j = 0
  · exact Or.inr hj
  · left
    have hE : Real.exp 1 < (11/4 : ℝ) :=
      Real.exp_one_lt_d9.trans (by norm_num)
    rw [← mul_one (j : ℝ),Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hE (Real.exp_nonneg _) hj

private theorem robin_of_divisor_sum {n : ℕ} (hn : 5040 < n)
    (hSum : (Nat.divisors n).sum id < 2*n) : SatisfiesRobin n := by
  have hEight : Real.exp 8 < (n : ℝ) := calc
    _ < (11/4 : ℝ)^8 := by simpa using (exp_one_pow_lt 8)
    _ < 5041 := by norm_num
    _ ≤ _ := by exact_mod_cast (show 5041 ≤ n by omega)
  have hTwo : Real.exp 2 < (8 : ℝ) := calc
    _ < (11/4 : ℝ)^2 := by simpa using (exp_one_pow_lt 2)
    _ < _ := by norm_num
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hLog : 8 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hnPos).mpr hEight
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hLogLog : 2 < Real.log (Real.log (n : ℝ)) :=
    (Real.lt_log_iff_exp_lt hLogPos).mpr (hTwo.trans hLog)
  have hExp : 1 ≤ Real.exp Real.eulerMascheroniConstant := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hFirst : (n : ℝ) ≤ Real.exp Real.eulerMascheroniConstant * (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hExp hnPos.le
  have hCast : (((Nat.divisors n).sum id : ℕ) : ℝ) < 2*(n : ℝ) := by exact_mod_cast hSum
  exact hCast.trans (calc
    2*(n : ℝ) = (n : ℝ)*2 := mul_comm _ _
    _ < (n : ℝ)*Real.log (Real.log (n : ℝ)) :=
      mul_lt_mul_of_pos_left hLogLog hnPos
    _ ≤ _ := mul_le_mul_of_nonneg_right hFirst (by linarith))

theorem prime_power_robin_ok : RobinLagariasRhDag.Specs.PrimePowerRobinEliminatorSpec := by
  intro p k hp _ hn
  exact (by
    have hSum : (Nat.divisors (p^k)).sum id < 2*p^k := by
      rw [Nat.divisors_prime_pow hp,Finset.sum_map]
      exact geometric_lt hp.two_le k
    exact robin_of_divisor_sum hn hSum)


end RobinLagariasRhDag.PrimePowerRobinEliminator
