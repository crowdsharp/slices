import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TwinJacobsthal.EulerConstantPreciseNumerics

namespace TwinJacobsthal.Pass95

private theorem lower_edge_exp :
    (5064 / 10000 : ℝ) ≤ Real.exp (-(57721607 / 100000000 + (83 / 50) / (161 / 10))) := by
  let x : ℝ := 57721607 / 100000000 + (83 / 50) / (161 / 10)
  have h := Real.exp_bound' (x := x) (by norm_num [x]) (by norm_num [x]) (n := 10) (by decide)
  have hu : Real.exp x ≤ 10000 / 5064 := h.trans (by norm_num [x, Finset.sum_range_succ, Nat.factorial])
  change (5064 / 10000 : ℝ) ≤ Real.exp (-x)
  rw [Real.exp_neg, ← one_div]
  convert one_div_le_one_div_of_le (Real.exp_pos x) hu using 1
  norm_num

private theorem upper_edge_exp :
    Real.exp (-(57721558 / 100000000 - (83 / 50) / 390 - 1 / 1000000)) ≤ (56386 / 100000 : ℝ) := by
  let x : ℝ := 57721558 / 100000000 - (83 / 50) / 390 - 1 / 1000000
  have h := Real.sum_le_exp_of_nonneg (x := x) (by norm_num [x]) 10
  have hl : (100000 / 56386 : ℝ) ≤ Real.exp x := calc
    _ ≤ ∑ i ∈ Finset.range 10, x ^ i / i.factorial := by norm_num [x, Finset.sum_range_succ, Nat.factorial]
    _ ≤ _ := h
  change Real.exp (-x) ≤ (56386 / 100000 : ℝ)
  rw [Real.exp_neg, ← one_div]
  convert one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100000 / 56386) hl using 1
  norm_num

/-- The lower sieve-density tail uses the minimum allowed exponential argument. -/
theorem lower_tail_arithmetic {L γ C δ : ℝ} (hL : 161 / 10 ≤ L)
    (hγ : γ ≤ 57721607 / 100000000) (hC : 66014673 / 100000000 ≤ C)
    (hδ : δ ≤ 1 / 100000) :
    2030791 / 1000000 ≤ (1 - δ) * (12 * C * Real.exp (-γ - 83 / 50 / L) ^ 2) := by
  have hratio : (83 / 50 : ℝ) / L ≤ (83 / 50) / (161 / 10) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hexp : (5064 / 10000 : ℝ) ≤ Real.exp (-γ - 83 / 50 / L) :=
    lower_edge_exp.trans (Real.exp_le_exp.mpr (by linarith))
  have hCpos : 0 ≤ C := by linarith
  have hcore := mul_le_mul (show (12 : ℝ) * (66014673 / 100000000) ≤ 12 * C by linarith)
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5064 / 10000) hexp 2)
    (sq_nonneg _) (by positivity : (0 : ℝ) ≤ 12 * C)
  calc
    _ ≤ (1 - 1 / 100000) * (12 * (66014673 / 100000000) * (5064 / 10000) ^ 2 : ℝ) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) hcore (by norm_num) (by linarith)

/-- The upper sieve-density tail uses the maximum allowed exponential argument. -/
theorem upper_tail_arithmetic {L γ C δ : ℝ} (hL : 390 ≤ L)
    (hγ : 57721558 / 100000000 ≤ γ) (hC : C ≤ 66016325 / 100000000)
    (hδ : δ ≤ 1 / 1000000) :
    12 * (C + δ) * Real.exp (-γ + 83 / 50 / L + δ) ^ 2 ≤ 2518824 / 1000000 := by
  have hratio : (83 / 50 : ℝ) / L ≤ (83 / 50) / 390 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hexp : Real.exp (-γ + 83 / 50 / L + δ) ≤ (56386 / 100000 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans upper_edge_exp
  calc
    _ ≤ 12 * (66016325 / 100000000 + 1 / 1000000) * Real.exp (-γ + 83 / 50 / L + δ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ 12 * (66016325 / 100000000 + 1 / 1000000) * (56386 / 100000) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2) (by norm_num)
    _ ≤ _ := by norm_num

end TwinJacobsthal.Pass95
