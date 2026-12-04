import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Exact power and logarithmic moments used for rational kernel enclosures. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 200000

theorem powerLog_intervalIntegrable (n : ℕ) :
    IntervalIntegrable (fun v : ℝ => v^n*Real.log v) volume 0 1 := by
  simpa only [mul_comm] using intervalIntegral.intervalIntegrable_log'.mul_continuousOn
    ((continuous_id.pow n).continuousOn : ContinuousOn (fun v : ℝ => v^n) (Set.uIcc 0 1))

theorem powerLog_integral (n : ℕ) :
    (∫ v in (0 : ℝ)..1, v^n*Real.log v) = -(1/((n : ℝ)+1)^2) := by
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun v => v^(n+1)*Real.log v/((n : ℝ)+1)-v^(n+1)/((n : ℝ)+1)^2
  have hF : Continuous F := by
    have he : F = fun v => v^n*(v*Real.log v)/((n : ℝ)+1)-v^(n+1)/((n : ℝ)+1)^2 := by
      funext v; dsimp [F]; rw [pow_succ]; ring
    rw [he]
    exact (((continuous_id.pow n).mul Real.continuous_mul_log).div_const _).sub
      ((continuous_id.pow (n+1)).div_const _)
  have hd (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt F (v^n*Real.log v) v := by
    have hp := (hasDerivAt_id v).pow (n+1)
    have h := ((hp.mul (Real.hasDerivAt_log hv.1.ne')).div_const ((n : ℝ)+1)).sub
      (hp.div_const (((n : ℝ)+1)^2))
    convert h using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,id_eq,mul_one]
    rw [pow_succ]
    simp only [mul_assoc,mul_inv_cancel₀ hv.1.ne',mul_one]
    field_simp
    <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hF.continuousOn hd (powerLog_intervalIntegrable n)
  simpa [F] using h

theorem powerRpow_intervalIntegrable (n : ℕ) :
    IntervalIntegrable (fun v : ℝ => v^(-(2/5 : ℝ))*v^n) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_continuousOn
    (continuous_id.pow n).continuousOn

theorem powerRpow_integral (n : ℕ) :
    (∫ v in (0 : ℝ)..1, v^(-(2/5 : ℝ))*v^n) = 1/((n : ℝ)+3/5) := by
  have hr : (-1 : ℝ) < -(2/5 : ℝ)+(n : ℝ) := by have hn := Nat.cast_nonneg (α:=ℝ) n; linarith
  have he : (∫ v in (0 : ℝ)..1, v^(-(2/5 : ℝ))*v^n) =
      ∫ v in (0 : ℝ)..1, v^(-(2/5 : ℝ)+(n : ℝ)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with v hv
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    rw [Real.rpow_add hv.1,Real.rpow_natCast]
  rw [he,integral_rpow (Or.inl hr)]
  have hpos : (0 : ℝ) < -(2/5 : ℝ)+(n : ℝ)+1 := by linarith
  rw [Real.one_rpow,Real.zero_rpow hpos.ne']
  congr 1 <;> ring

noncomputable def kernelPoly (c : ℕ → ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m+1), c k*v^k

theorem kernelPoly_log_integrable (c : ℕ → ℝ) (m : ℕ) :
    IntervalIntegrable (fun v : ℝ => kernelPoly c m v*Real.log v) volume 0 1 := by
  simp only [kernelPoly,Finset.sum_mul]
  have h := IntervalIntegrable.sum (Finset.range (m+1))
    (f:=fun k v => c k*v^k*Real.log v) (fun k hk => by
      simpa only [mul_assoc] using (powerLog_intervalIntegrable k).const_mul (c k))
  convert h using 1
  funext v
  simp only [Finset.sum_apply]

theorem kernelPoly_log_integral (c : ℕ → ℝ) (m : ℕ) :
    (∫ v in (0 : ℝ)..1, kernelPoly c m v*Real.log v) =
      -∑ k ∈ Finset.range (m+1), c k/((k : ℝ)+1)^2 := by
  simp only [kernelPoly,Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [mul_assoc,intervalIntegral.integral_const_mul,powerLog_integral]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  · intro k hk
    simpa only [mul_assoc] using (powerLog_intervalIntegrable k).const_mul (c k)

theorem kernelPoly_rpow_integrable (c : ℕ → ℝ) (m : ℕ) :
    IntervalIntegrable (fun v : ℝ => v^(-(2/5 : ℝ))*kernelPoly c m v) volume 0 1 := by
  simp only [kernelPoly,Finset.mul_sum]
  have h := IntervalIntegrable.sum (Finset.range (m+1))
    (f:=fun k v => v^(-(2/5 : ℝ))*(c k*v^k)) (by
      intro k hk
      convert (powerRpow_intervalIntegrable k).const_mul (c k) using 1
      funext v; ring)
  convert h using 1
  funext v
  simp only [Finset.sum_apply]

theorem kernelPoly_rpow_integral (c : ℕ → ℝ) (m : ℕ) :
    (∫ v in (0 : ℝ)..1, v^(-(2/5 : ℝ))*kernelPoly c m v) =
      ∑ k ∈ Finset.range (m+1), c k/((k : ℝ)+3/5) := by
  simp only [kernelPoly,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    have he : (fun v : ℝ => v^(-(2/5 : ℝ))*(c k*v^k)) = fun v => c k*(v^(-(2/5 : ℝ))*v^k) := by
      funext v; ring
    rw [he,intervalIntegral.integral_const_mul,powerRpow_integral]
    ring
  · intro k hk
    convert (powerRpow_intervalIntegrable k).const_mul (c k) using 1
    funext v; ring

end TwinBrunSieve
