import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Minkowski Geometry-of-Numbers Asymptotic Root-Discriminant Floor lim_{n→∞} (π/4)·(n^n / n!)^{2/n} = (π/4) e² ≈ 5.803 (`Minkowski totally complex factor (pi / 4) * exp(2) >= C  (5.803405...; Odlyzko explicit formula pushes |Delta_K|^(1/n) > 22)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (Real.pi / 4) * Real.exp 2 ∧ ∀ n : ℕ, 2 ≤ n → 1 < ((n : ℝ) ^ n / (Nat.factorial n : ℝ))

private theorem exp_one_bracket :
    (2.7182818284590452353602874 : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (2.7182818284590452353602875 : ℝ) := by
  have hlo := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 30
  have hhi := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1)
    (le_refl (1 : ℝ)) (by norm_num : (0 : ℕ) < 30)
  simp_rw [Finset.sum_range_succ] at hlo hhi
  constructor
  · exact le_trans (by norm_num) hlo
  · refine hhi.trans ?_
    norm_num

theorem minkowski_root_bracket :
    (58033510893408468090/10000000000000000000 : ℝ) ≤ (Real.pi / 4) * Real.exp 2 ∧
      (Real.pi / 4) * Real.exp 2 < (58033510893408468091/10000000000000000000 : ℝ) := by
  have he : (Real.exp 1)^2 = Real.exp 2 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  rw [← he]
  obtain ⟨heLower, heUpper⟩ := exp_one_bracket
  have hLower := div_le_div_of_nonneg_right Real.pi_gt_d20.le (by norm_num : (0 : ℝ) ≤ 4)
  have hUpper := div_le_div_of_nonneg_right Real.pi_lt_d20.le (by norm_num : (0 : ℝ) ≤ 4)
  constructor
  · calc
      _ ≤ (3.14159265358979323846 : ℝ) / 4 * (2.7182818284590452353602874 : ℝ)^2 := by
        norm_num
      _ ≤ _ := mul_le_mul hLower (pow_le_pow_left₀ (by norm_num) heLower 2)
        (by positivity) (by positivity)
  · calc
      _ ≤ (3.14159265358979323847 : ℝ) / 4 * (2.7182818284590452353602875 : ℝ)^2 :=
        mul_le_mul hUpper (pow_le_pow_left₀ (by positivity) heUpper 2)
          (by positivity) (by positivity)
      _ < _ := by norm_num

theorem target_bound : target_pred (58033510893408468090/10000000000000000000) := by
  constructor
  · exact minkowski_root_bracket.1
  · intro n hn
    have hN : n.factorial < n^n := by
      rw [← Nat.descFactorial_self]
      exact Nat.descFactorial_lt_pow (by omega) hn
    apply (one_lt_div (by positivity : (0 : ℝ)<n.factorial)).2
    exact_mod_cast hN

theorem witness_bound : ¬ target_pred (58033510893408468091/10000000000000000000) :=
  fun h => (not_lt_of_ge h.1) minkowski_root_bracket.2

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.witness_bound
