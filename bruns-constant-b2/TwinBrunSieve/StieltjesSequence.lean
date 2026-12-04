import TwinBrunSieve.StieltjesLocalError
import TwinBrunSieve.DivisorHyperbola
import TwinBrunSieve.SmallPrimeLogs

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 3000000

noncomputable def logHarmonicSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)/(k : ℝ)
noncomputable def stieltjesCenter (n : ℕ) : ℝ :=
  logHarmonicSum n-(Real.log n)^2/2-Real.log n/(2*(n : ℝ))-
    (1-Real.log n)/(12*(n : ℝ)^2)
noncomputable def stieltjesRadius (n : ℕ) : ℝ :=
  (Real.log n+1)/(12*(n : ℝ)^4)

theorem logHarmonicSum_succ (n : ℕ) :
    logHarmonicSum (n+1) = logHarmonicSum n+Real.log (n+1 : ℕ)/(n+1 : ℕ) :=
  Finset.sum_Icc_succ_top (by omega) _

theorem stieltjes_log_step {n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ)+1) = Real.log n+Real.log (1+(n : ℝ)⁻¹) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n : ℝ)*(1+(n : ℝ)⁻¹) = (n : ℝ)+1 := by field_simp <;> ring
  rw [← he, Real.log_mul hn0 (by positivity)]

theorem stieltjesCenter_step {n : ℕ} (hn : 0 < n) :
    stieltjesCenter (n+1)-stieltjesCenter n =
      -Real.log n*gammaErrorUpper ((n : ℝ)⁻¹)+stieltjesLocalB ((n : ℝ)⁻¹) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ)+1 ≠ 0 := by positivity
  have ht : 1+(n : ℝ)⁻¹ ≠ 0 := by positivity
  unfold stieltjesCenter
  rw [logHarmonicSum_succ]
  push_cast
  rw [stieltjes_log_step hn]
  unfold gammaErrorUpper gammaStep stieltjesLocalB
  field_simp
  <;> ring

/-- A simple telescoping fourth-power budget, valid on the full local range. -/
theorem stieltjes_fourth_difference {t : ℝ} (ht : 0 ≤ t) (hhalf : t ≤ 1/2) :
    t^5 ≤ t^4-(t/(1+t))^4 := by
  have h1 : t ≤ 1 := by linarith
  have h2 := pow_le_of_le_one ht h1 (by decide : (2 : ℕ) ≠ 0)
  have h3 := pow_le_of_le_one ht h1 (by decide : (3 : ℕ) ≠ 0)
  have h4 := pow_le_of_le_one ht h1 (by decide : (4 : ℕ) ≠ 0)
  have hp : 0 ≤ 3+2*t-2*t^2-3*t^3-t^4 := by nlinarith
  have hn : 1+t ≠ 0 := by linarith
  have he : t^4-(t/(1+t))^4-t^5 =
      t^5*(3+2*t-2*t^2-3*t^3-t^4)/(1+t)^4 := by field_simp <;> ring
  have hb : 0 ≤ t^5*(3+2*t-2*t^2-3*t^3-t^4)/(1+t)^4 := by positivity
  linarith

theorem stieltjesRadius_local {t L : ℝ} (ht : 0 ≤ t) (hhalf : t ≤ 1/2)
    (hL : 0 ≤ L) :
    L*t^5/12 ≤ ((L+1)*t^4-(L+Real.log (1+t)+1)*(t/(1+t))^4)/12 := by
  have hd := stieltjes_fourth_difference ht hhalf
  have hl : Real.log (1+t) ≤ t := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+t)
    linarith
  have hr0 : 0 ≤ t/(1+t) := by positivity
  have hrt : t/(1+t) ≤ t := by
    apply (div_le_iff₀ (by linarith : 0<1+t)).mpr
    nlinarith
  have hr4 := pow_le_pow_left₀ hr0 hrt 4
  have hprod := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ L+1)
  have hlogprod := mul_le_mul_of_nonneg_right hl (pow_nonneg hr0 4)
  have hrprod := mul_le_mul_of_nonneg_left hr4 ht
  nlinarith

theorem stieltjesRadius_step {n : ℕ} (hn : 8 ≤ n) :
    Real.log n*((n : ℝ)⁻¹)^5/12 ≤ stieltjesRadius n-stieltjesRadius (n+1) := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht : (n : ℝ)⁻¹ ≤ 1/2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<2)
      (by linarith : (2 : ℝ) ≤ n)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h := stieltjesRadius_local (inv_nonneg.mpr hn0.le) ht hlog
  have hp : (n : ℝ)+1 ≠ 0 := by positivity
  have hi : 1+(n : ℝ)⁻¹ ≠ 0 := by positivity
  convert h using 1
  unfold stieltjesRadius
  push_cast
  rw [stieltjes_log_step (by omega)]
  field_simp
  <;> ring

theorem stieltjes_log_lower {n : ℕ} (hn : 8 ≤ n) : 2 ≤ Real.log (n : ℝ) := by
  have h := (Real.log_le_log (by norm_num : (0 : ℝ)<8)
    (by exact_mod_cast hn : (8 : ℝ) ≤ n))
  have h8 : Real.log (8 : ℝ) = 3*Real.log 2 := by
    rw [show (8 : ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  rw [h8] at h
  have hl := log_2_six_decimal
  linarith

/-- Both signs of each increment fit in the telescoping radius budget. -/
theorem stieltjesCenter_step_bounds {n : ℕ} (hn : 8 ≤ n) :
    -(stieltjesRadius n-stieltjesRadius (n+1)) ≤ stieltjesCenter (n+1)-stieltjesCenter n ∧
    stieltjesCenter (n+1)-stieltjesCenter n ≤ stieltjesRadius n-stieltjesRadius (n+1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have ht0 := (inv_pos.mpr hn0).le
  have ht1 : (n : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ hn0]; linarith [show (8 : ℝ) ≤ n by exact_mod_cast hn]
  have hA0 := gammaErrorUpper_nonneg ht0
  have hA := gammaErrorUpper_fifth_bound ht0
  have hB0 := stieltjesLocalB_nonneg ht0 ht1
  have hB := stieltjesLocalB_fifth_bound ht0
  have hL := stieltjes_log_lower hn
  have hr := stieltjesRadius_step hn
  have ht5 : 0 ≤ ((n : ℝ)⁻¹)^5 := pow_nonneg ht0 _
  have hmul := mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ Real.log (n : ℝ))
  have hmul0 := mul_nonneg (by linarith : 0 ≤ Real.log (n : ℝ)) hA0
  have hLp := mul_nonneg (by linarith : 0 ≤ Real.log (n : ℝ)-1) ht5
  rw [stieltjesCenter_step (by omega)]
  constructor <;> nlinarith

theorem stieltjesRadius_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ stieltjesRadius n := by
  have h : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  unfold stieltjesRadius
  positivity

theorem stieltjes_lower_monotone :
    Monotone (fun n : ℕ => stieltjesCenter (n+8)-stieltjesRadius (n+8)) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (stieltjesCenter_step_bounds (n:=n+8) (by omega)).1
  have he : n+1+8 = n+8+1 := by omega
  rw [he]
  linarith

theorem stieltjes_upper_antitone :
    Antitone (fun n : ℕ => stieltjesCenter (n+8)+stieltjesRadius (n+8)) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := (stieltjesCenter_step_bounds (n:=n+8) (by omega)).2
  have he : n+1+8 = n+8+1 := by omega
  rw [he]
  linarith

end TwinBrunSieve
