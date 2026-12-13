import SingletonPlotkinBinaryDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SingletonPlotkinBinaryDag.PlotkinParityQuadraticArithmeticAdapter


theorem plotkin_parity_arith_ok : SingletonPlotkinBinaryDag.Specs.PlotkinParityQuadraticArithmeticAdapterSpec := by
  intro n M d hn h
  have hsum : M / 2 + (M + 1) / 2 = M := by omega
  have hsumZ : ((M / 2 : ℕ) : ℤ) + (((M + 1) / 2 : ℕ) : ℤ) = (M : ℤ) := by exact_mod_cast hsum
  have hprodZ : (4 : ℤ) * (((M / 2 : ℕ) : ℤ) * (((M + 1) / 2 : ℕ) : ℤ)) ≤
      (M : ℤ) * (M : ℤ) := by
    rw [← hsumZ]
    nlinarith only [sq_nonneg (((M / 2 : ℕ) : ℤ) - (((M + 1) / 2 : ℕ) : ℤ))]
  have hprod : 4 * ((M / 2) * ((M + 1) / 2)) ≤ M * M := by exact_mod_cast hprodZ
  have htwice : 2 * (M * (M - 1) * d) ≤ n * (M * M) := by
    calc
      _ ≤ 2 * (2 * n * ((M / 2) * ((M + 1) / 2))) := Nat.mul_le_mul_left 2 h
      _ = n * (4 * ((M / 2) * ((M + 1) / 2))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left n hprod
  cases M with
  | zero => simp
  | succ M =>
    rw [Nat.succ_sub_one] at htwice
    have ht : (M + 1) * (2 * M * d) ≤ (M + 1) * (n * (M + 1)) := by
      convert htwice using 1 <;> ring
    have hc := Nat.le_of_mul_le_mul_left ht (Nat.zero_lt_succ M)
    rw [Nat.mul_sub_left_distrib]
    apply Nat.sub_le_iff_le_add.mpr
    change (M + 1) * (2 * d) ≤ 2 * d + (M + 1) * n
    nlinarith only [hc]

end SingletonPlotkinBinaryDag.PlotkinParityQuadraticArithmeticAdapter
