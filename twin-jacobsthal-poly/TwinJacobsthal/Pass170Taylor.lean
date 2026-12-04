import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Linarith

namespace TwinJacobsthal.Pass170
open scoped BigOperators
noncomputable section

noncomputable def expTaylor (r : ℚ) : ℚ := ∑ k ∈ Finset.range 12, r^k / k.factorial

noncomputable def expTaylorHi (r : ℚ) : ℚ := expTaylor r + 2*r^12 / (12:ℕ).factorial

theorem exp_taylor_enclosure {r : ℚ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    (expTaylor r : ℝ) ≤ Real.exp r ∧ Real.exp r ≤ (expTaylorHi r : ℝ) := by
  have hreal : (0:ℝ) ≤ (r:ℝ) := by exact_mod_cast h₀
  have hreal' : (r:ℝ) ≤ 1 := by exact_mod_cast h₁
  have hlo := Real.sum_le_exp_of_nonneg hreal 12
  have hhi := Real.exp_bound' hreal hreal' (show 0 < 12 by decide)
  have htail := mul_le_mul_of_nonneg_left
    (show (13:ℝ)/((12:ℕ).factorial*12) ≤ 2/(12:ℕ).factorial by norm_num [Nat.factorial])
    (pow_nonneg hreal 12)
  have hT : (expTaylor r:ℝ) = ∑ k ∈ Finset.range 12, (r:ℝ)^k / k.factorial := by
    simp [expTaylor,Rat.cast_sum]
  constructor
  · rwa [hT]
  · unfold expTaylorHi
    push_cast
    rw [hT]
    norm_num [Nat.factorial,div_eq_mul_inv] at hhi htail ⊢
    linarith only [hhi,htail]


/-- Range reduction evaluates the exponent at a rational argument in
`[0, 1]` and raises the enclosure endpoints to an integer power. -/
theorem exp_taylor_range_reduction (r : ℚ) (m : ℕ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    ((expTaylor r)^m:ℝ) ≤ Real.exp ((m:ℝ)*r) ∧
      Real.exp ((m:ℝ)*r) ≤ ((expTaylorHi r)^m:ℝ) := by
  have h := exp_taylor_enclosure h₀ h₁
  have hlo : (0:ℝ) ≤ (expTaylor r:ℝ) := by
    rw [expTaylor,Rat.cast_sum]
    have hr : (0:ℝ) ≤ (r:ℝ) := by exact_mod_cast h₀
    exact Finset.sum_nonneg (fun i _ => by push_cast; positivity)
  rw [Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ hlo h.1 _, pow_le_pow_left₀ (Real.exp_pos _).le h.2 _⟩

/-- Rational exponential enclosures can be used as logarithm certificates. -/
theorem log_enclosure_of_exp {q a b : ℚ} (hq : 0 < q)
    (ha : Real.exp a ≤ (q:ℝ)) (hb : (q:ℝ) ≤ Real.exp b) :
    (a:ℝ) ≤ Real.log q ∧ Real.log q ≤ (b:ℝ) := by
  have hq' : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  exact ⟨(Real.le_log_iff_exp_le hq').mpr ha,(Real.log_le_iff_le_exp hq').mpr hb⟩

end
end TwinJacobsthal.Pass170
