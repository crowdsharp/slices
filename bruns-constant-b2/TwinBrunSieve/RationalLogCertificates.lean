import TwinBrunSieve.PrimeSumTails
import TwinBrunSieve.GammaEnclosure

namespace TwinBrunSieve
open scoped BigOperators

/-- Exact rational Taylor approximation to log q near q=1. -/
def rationalLogApprox (q : ℚ) (m : ℕ) : ℚ :=
  -(∑ i ∈ Finset.range m, (1-q)^(i+1)/(i+1 : ℚ))
def rationalLogError (q : ℚ) (m : ℕ) : ℚ :=
  |1-q|^(m+1)/(1-|1-q|)

theorem rationalLogApprox_cast (q : ℚ) (m : ℕ) :
    (rationalLogApprox q m : ℝ) =
      -(∑ i ∈ Finset.range m, (1-(q : ℝ))^(i+1)/(i+1 : ℝ)) := by
  unfold rationalLogApprox
  push_cast
  rfl

theorem rationalLogError_cast (q : ℚ) (m : ℕ) :
    (rationalLogError q m : ℝ) = |1-(q : ℝ)|^(m+1)/(1-|1-(q : ℝ)|) := by
  unfold rationalLogError
  push_cast
  rfl

theorem rationalLog_abs_error {q : ℚ} (hq : |1-q| < 1) (m : ℕ) :
    |Real.log (q : ℝ)-(rationalLogApprox q m : ℝ)| ≤ (rationalLogError q m : ℝ) := by
  have hqR : |1-(q : ℝ)| < 1 := by exact_mod_cast hq
  have h := Real.abs_log_sub_add_sum_range_le hqR m
  rw [rationalLogApprox_cast,rationalLogError_cast]
  simpa only [sub_sub_cancel,sub_neg_eq_add,add_comm] using h

/-- The reference value has a previously proved absolute error of 10^-10. -/
def rationalLogTwo : ℚ := 287209/414355
def scaledLogApprox (q : ℚ) (k : ℤ) (m : ℕ) : ℚ :=
  (k : ℚ)*rationalLogTwo+rationalLogApprox q m
def scaledLogError (q : ℚ) (k : ℤ) (m : ℕ) : ℚ :=
  |(k : ℚ)|/(10^10)+rationalLogError q m

theorem scaledLog_abs_error {q : ℚ} (hq : 0 < q) (hsmall : |1-q| < 1)
    (k : ℤ) (m : ℕ) :
    |Real.log ((2 : ℝ)^k*(q : ℝ))-(scaledLogApprox q k m : ℝ)| ≤
      (scaledLogError q k m : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have htwo : |Real.log 2-(rationalLogTwo : ℝ)| ≤ (1/10^10 : ℝ) := by
    simpa [rationalLogTwo] using Real.log_two_near_10
  have he : Real.log ((2 : ℝ)^k*(q : ℝ))-(scaledLogApprox q k m : ℝ) =
      (k : ℝ)*(Real.log 2-(rationalLogTwo : ℝ))+
        (Real.log (q : ℝ)-(rationalLogApprox q m : ℝ)) := by
    rw [Real.log_mul (by positivity) hqR.ne',Real.log_zpow]
    unfold scaledLogApprox
    push_cast
    ring
  rw [he]
  calc
    _ ≤ |(k : ℝ)*(Real.log 2-(rationalLogTwo : ℝ))|+
        |Real.log (q : ℝ)-(rationalLogApprox q m : ℝ)| := abs_add _ _
    _ ≤ |(k : ℝ)| * (1/10^10)+(rationalLogError q m : ℝ) := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left htwo (abs_nonneg _))
        (rationalLog_abs_error hsmall m)
    _ = _ := by
      unfold scaledLogError
      push_cast
      ring

/-- All certificate premises are rational inequalities and an exact scaling identity. -/
theorem rational_log_certificate {x q lo hi : ℚ} (k : ℤ) (m : ℕ)
    (hq : 0 < q) (hsmall : |1-q| < 1) (hx : x=2^k*q)
    (hlo : lo ≤ scaledLogApprox q k m-scaledLogError q k m)
    (hhi : scaledLogApprox q k m+scaledLogError q k m ≤ hi) :
    (lo : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (hi : ℝ) := by
  have he : (x : ℝ)=(2 : ℝ)^k*(q : ℝ) := by
    have h := congrArg (fun z : ℚ => (z : ℝ)) hx
    push_cast at h
    exact h
  have h := abs_le.mp (scaledLog_abs_error hq hsmall k m)
  have hl : (lo : ℝ) ≤ (scaledLogApprox q k m : ℝ)-(scaledLogError q k m : ℝ) := by
    exact_mod_cast hlo
  have hu : (scaledLogApprox q k m : ℝ)+(scaledLogError q k m : ℝ) ≤ (hi : ℝ) := by
    exact_mod_cast hhi
  rw [he]
  constructor <;> linarith

end TwinBrunSieve
