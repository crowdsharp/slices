import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Elementary Binomial Upper Bound:
    for `1 ≤ k ≤ n`, `C(n, k) ≤ (C · n / k)^k` (exact `C = e`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    (Nat.choose n k : ℝ) ≤ (C * (n : ℝ) / (k : ℝ)) ^ k

end SharpBounds

namespace SharpBounds

/- @donor: binomial-upper-exp-coefficient | The factorial-exponential estimate gives the binomial coefficient bound with coefficient exp 1. -/
theorem choose_le_exp_mul_ratio (n k : ℕ) (hk : 1≤k) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n:ℝ)/(k:ℝ))^k := by
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hfact : 0 < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have he : Real.exp (k:ℝ) = Real.exp 1 ^ k := by simpa using Real.exp_nat_mul 1 k
  have h := Real.pow_div_factorial_le_exp (k:ℝ) hkpos.le k
  rw [he] at h
  calc
    _ ≤ (n:ℝ)^k/(Nat.factorial k : ℝ) := Nat.choose_le_pow_div k n
    _ = ((n:ℝ)/(k:ℝ))^k * ((k:ℝ)^k/(Nat.factorial k:ℝ)) := by
      rw [div_pow]
      field_simp [hkpos.ne',hfact.ne'] <;> ring
    _ ≤ ((n:ℝ)/(k:ℝ))^k * Real.exp 1^k :=
      mul_le_mul_of_nonneg_left h (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hkpos.le) _)
    _ = _ := by rw [←mul_pow]; congr 1; ring

example : (Nat.choose 2 1 : ℝ) ≤ (Real.exp 1 * (2:ℝ)/1)^1 :=
  choose_le_exp_mul_ratio 2 1 (by norm_num)
/- @end_donor -/

theorem target_bound : target_pred (271828182845904523537/100000000000000000000 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro n k hk hkn
  have hexp : Real.exp 1 ≤ (271828182845904523537/100000000000000000000 : ℝ) := by
    have h := (abs_sub_le_iff.mp Real.exp_one_near_20).1
    exact (sub_le_iff_le_add.mp h).trans (by norm_num)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hk' : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  exact (choose_le_exp_mul_ratio n k hk).trans (pow_le_pow_left₀
    (div_nonneg (mul_nonneg (Real.exp_pos _).le hn) hk')
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hn) hk') _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
