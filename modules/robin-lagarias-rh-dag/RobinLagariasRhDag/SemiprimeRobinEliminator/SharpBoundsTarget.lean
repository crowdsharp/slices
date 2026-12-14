import RobinLagariasRhDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace RobinLagariasRhDag.SemiprimeRobinEliminator

open RobinLagariasRhDag.Specs
open scoped BigOperators

private theorem exp_one_pow_lt (j : ℕ) : Real.exp j < (11/4 : ℝ)^j ∨ j = 0 := by
  by_cases hj : j = 0
  · exact Or.inr hj
  · left
    have hE : Real.exp 1 < (11/4 : ℝ) :=
      Real.exp_one_lt_d9.trans (by norm_num)
    rw [← mul_one (j : ℝ),Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hE (Real.exp_nonneg _) hj

private theorem robin_of_divisor_sum {n : ℕ} (hn : 5040 < n)
    (hSum : (Nat.divisors n).sum id ≤ 2*n) : SatisfiesRobin n := by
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
  have hCast : (((Nat.divisors n).sum id : ℕ) : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast hSum
  exact hCast.trans_lt (calc
    2*(n : ℝ) = (n : ℝ)*2 := mul_comm _ _
    _ < (n : ℝ)*Real.log (Real.log (n : ℝ)) :=
      mul_lt_mul_of_pos_left hLogLog hnPos
    _ ≤ _ := mul_le_mul_of_nonneg_right hFirst (by linarith))


theorem semiprime_robin_ok : RobinLagariasRhDag.Specs.SemiprimeRobinEliminatorSpec := by
  intro p q hp hq hpq hn
  apply robin_of_divisor_sum hn
  have hco : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have primeSum (a : ℕ) (ha : a.Prime) : (∑ d ∈ a.divisors, d) = a+1 := by
    rw [ha.divisors,Finset.sum_insert (by simp [ha.ne_one.symm]),Finset.sum_singleton]
    omega
  have hpqSum : (Nat.divisors (p*q)).sum id = (p+1)*(q+1) := by
    simpa only [id_eq, primeSum p hp, primeSum q hq] using hco.sum_divisors_mul
  rw [hpqSum]
  have hp2 : 2 ≤ p := hp.two_le
  have hq3 : 3 ≤ q := by omega
  have hP : 2*(p+1) ≤ 3*p := by omega
  have hQ : 3*(q+1) ≤ 4*q := by omega
  have hBound := Nat.mul_le_mul hP hQ
  have hEq₁ : 2*(p+1)*(3*(q+1)) = 6*((p+1)*(q+1)) := by ring
  have hEq₂ : 3*p*(4*q) = 6*(2*(p*q)) := by ring
  rw [hEq₁,hEq₂] at hBound
  omega


end RobinLagariasRhDag.SemiprimeRobinEliminator
