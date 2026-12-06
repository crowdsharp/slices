import Mathlib.Analysis.Real.Pi.Bounds
import JacobsthalFormal.ZetaSharpenedPerronMertensV225
import JacobsthalFormal.FastSharpLogV226
import JacobsthalFormal.ExponentialSoundness
import JacobsthalFormal.ZetaConstantCertificateDataV226
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Kernel-certified two-sided rational enclosures for all 7 rows of Table 3
(`K`, `b`, `c`, `d`, `E`, `A_0`, `C` in both Pass 129 and Theorem 1.4(1)
sharpened form) and the quantitative reduction ratio `C / C_sharp > 3.63844e13`. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000
namespace JacobsthalFormal
open JacobsthalLean

noncomputable section

theorem piCertIv_sound : Encloses piCertIv Real.pi := by
  dsimp [Encloses, piCertIv, ivScale]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem exp1CertIv_sound : Encloses exp1CertIv (Real.exp 1) :=
  encloses_expPos (by simpa using encloses_ofNat 1) exp1CertIv_checked

theorem log122CertIv_sound : Encloses log122CertIv (Real.log 122) := by
  simpa only [Nat.cast_ofNat] using encloses_sharpLogPosNat log122CertIv_checked

theorem kOrigIv_sound : Encloses kOrigIv zetaLocalRemainderCoefficient := by
  have hc := evalKOrig_checked
  unfold evalKOrig at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨f, hf, q, hq, ho⟩ := hc
  have hs : Encloses (NIV.add (NIV.ofNat 288) q) zetaLocalRemainderCoefficient := by
    unfold zetaLocalRemainderCoefficient
    simpa only [Nat.cast_ofNat] using
      encloses_add (encloses_ofNat 288) (encloses_div (encloses_frac hf) sharpLogSixFifths_sound hq)
  rwa [Option.some.inj ho] at hs

theorem kSharpIv_sound : Encloses kSharpIv zetaLocalRemainderCoefficientSharp := by
  have hc := evalKSharp_checked
  unfold evalKSharp at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨f, hf, q, hq, ho⟩ := hc
  have hs : Encloses (NIV.add (NIV.ofNat 40) q) zetaLocalRemainderCoefficientSharp := by
    unfold zetaLocalRemainderCoefficientSharp
    simpa only [Nat.cast_ofNat] using
      encloses_add (encloses_ofNat 40) (encloses_div (encloses_frac hf) sharpLogSixFifths_sound hq)
  rwa [Option.some.inj ho] at hs

theorem bCertIv_sound : Encloses bCertIv zetaContourLogConstant := by
  have hs : Encloses (NIV.add log122CertIv (NIV.ofNat 2)) zetaContourLogConstant := by
    unfold zetaContourLogConstant
    simpa only [Nat.cast_ofNat] using encloses_add log122CertIv_sound (encloses_ofNat 2)
  rwa [bCertIv_checked] at hs

theorem cOrigIv_sound : Encloses cOrigIv zetaContourLinearConstant := by
  have hs : Encloses (NIV.add (NIV.ofNat 1) (NIV.mul kOrigIv bCertIv)) zetaContourLinearConstant := by
    unfold zetaContourLinearConstant
    simpa only [Nat.cast_one] using encloses_add (encloses_ofNat 1) (encloses_mul kOrigIv_sound bCertIv_sound)
  rwa [cOrigIv_checked] at hs

theorem cSharpIv_sound : Encloses cSharpIv zetaContourLinearConstantSharp := by
  have hs : Encloses (NIV.add (NIV.ofNat 1) (NIV.mul kSharpIv bCertIv)) zetaContourLinearConstantSharp := by
    unfold zetaContourLinearConstantSharp
    simpa only [Nat.cast_one] using encloses_add (encloses_ofNat 1) (encloses_mul kSharpIv_sound bCertIv_sound)
  rwa [cSharpIv_checked] at hs

theorem dOrigIv_sound : Encloses dOrigIv zetaContourQuadraticConstant := by
  have hc := evalDOrig_checked
  unfold evalDOrig at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨q, hq, ho⟩ := hc
  have hnum := encloses_mul (encloses_add (encloses_mul (encloses_ofNat 4000) cOrigIv_sound) (encloses_ofNat 4)) bCertIv_sound
  have hs : Encloses (NIV.add q (NIV.mul (NIV.ofNat 1216) bCertIv)) zetaContourQuadraticConstant := by
    unfold zetaContourQuadraticConstant
    simpa only [Nat.cast_ofNat] using
      encloses_add (encloses_div hnum sharpLogSixFifths_sound hq) (encloses_mul (encloses_ofNat 1216) bCertIv_sound)
  rwa [Option.some.inj ho] at hs

theorem dSharpIv_sound : Encloses dSharpIv zetaContourQuadraticConstantSharp := by
  have hc := evalDSharp_checked
  unfold evalDSharp at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨q, hq, ho⟩ := hc
  have hnum := encloses_mul (encloses_add (encloses_mul (encloses_ofNat 4000) cSharpIv_sound) (encloses_ofNat 4)) bCertIv_sound
  have hs : Encloses (NIV.add q (NIV.mul (NIV.ofNat 160) bCertIv)) zetaContourQuadraticConstantSharp := by
    unfold zetaContourQuadraticConstantSharp
    simpa only [Nat.cast_ofNat] using
      encloses_add (encloses_div hnum sharpLogSixFifths_sound hq) (encloses_mul (encloses_ofNat 160) bCertIv_sound)
  rwa [Option.some.inj ho] at hs

theorem eOrigIv_sound : Encloses eOrigIv smoothedMangoldtDecayCoefficient := by
  have hc := evalEOrig_checked
  unfold evalEOrig at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨t2, ht2, t3, ht3, ho⟩ := hc
  have hp1 := encloses_mul (encloses_ofNat 2) (encloses_add (encloses_mul (encloses_ofNat 4000) cOrigIv_sound) dOrigIv_sound)
  have hp2 := encloses_div (encloses_mul (encloses_mul (encloses_ofNat 2) exp1CertIv_sound) (encloses_add (encloses_ofNat 1) dOrigIv_sound)) piCertIv_sound ht2
  have hp3 := encloses_div (encloses_mul (encloses_ofNat 6) exp1CertIv_sound) piCertIv_sound ht3
  have hs : Encloses (NIV.add (NIV.add (NIV.mul (NIV.ofNat 2) (NIV.add (NIV.mul (NIV.ofNat 4000) cOrigIv) dOrigIv)) t2) t3)
      smoothedMangoldtDecayCoefficient := by
    unfold smoothedMangoldtDecayCoefficient
    simpa only [Nat.cast_one, Nat.cast_ofNat] using encloses_add (encloses_add hp1 hp2) hp3
  rwa [Option.some.inj ho] at hs

theorem eSharpIv_sound : Encloses eSharpIv smoothedMangoldtDecayCoefficientSharp := by
  have hc := evalESharp_checked
  unfold evalESharp at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨t2, ht2, t3, ht3, ho⟩ := hc
  have hp1 := encloses_mul (encloses_ofNat 2) (encloses_add (encloses_mul (encloses_ofNat 4000) cSharpIv_sound) dSharpIv_sound)
  have hp2 := encloses_div (encloses_mul (encloses_mul (encloses_ofNat 2) exp1CertIv_sound) (encloses_add (encloses_ofNat 1) dSharpIv_sound)) piCertIv_sound ht2
  have hp3 := encloses_div (encloses_mul (encloses_ofNat 6) exp1CertIv_sound) piCertIv_sound ht3
  have hs : Encloses (NIV.add (NIV.add (NIV.mul (NIV.ofNat 2) (NIV.add (NIV.mul (NIV.ofNat 4000) cSharpIv) dSharpIv)) t2) t3)
      smoothedMangoldtDecayCoefficientSharp := by
    unfold smoothedMangoldtDecayCoefficientSharp
    simpa only [Nat.cast_one, Nat.cast_ofNat] using encloses_add (encloses_add hp1 hp2) hp3
  rwa [Option.some.inj ho] at hs

theorem a0Orig133Iv_sound : Encloses a0Orig133Iv (mangoldtLogDecayConstant / (10 : ℝ) ^ 133) := by
  have hc := evalA0Orig133_checked
  unfold evalA0Orig133 at hc
  dsimp only at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨eSc, heSc, f16, hf16, cSc, hcSc, ho⟩ := hc
  have hln4 : (1 : ℝ) + 2 * Real.log 2 = 1 + Real.log 4 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; norm_num
  have hsq4 : Encloses (NIV.squareN (NIV.add (NIV.ofNat 1) (NIV.mul (NIV.ofNat 2) sharpLogTwo)) 1)
      ((1 + Real.log 4) ^ 2) := by
    have h1 := encloses_squareN (encloses_add (encloses_ofNat 1) (encloses_mul (encloses_ofNat 2) sharpLogTwo_sound)) 1
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at h1
    rwa [hln4] at h1
  have hf16_eq : (Nat.factorial 16 : ℝ) = 20922789888000 := by exact_mod_cast fact16_val_checked
  have heSc' := encloses_div eOrigIv_sound (encloses_ofNat 1000000000) heSc
  have hf16' := encloses_frac hf16
  have hcSc' := encloses_squareN (encloses_div (encloses_mul (encloses_ofNat 4000) cOrigIv_sound) (encloses_ofNat 10000000) hcSc) 4
  have hprod := encloses_mul (encloses_mul hsq4 heSc') (encloses_mul hf16' hcSc')
  norm_num only [Nat.cast_ofNat] at hprod
  have hid : (1 + Real.log 4)^2 * (smoothedMangoldtDecayCoefficient / 1000000000) *
      ((20922789888000 / 1000000000000 : ℝ) * (4000 * zetaContourLinearConstant / 10000000) ^ 16) =
      mangoldtLogDecayConstant / (10 : ℝ) ^ 133 := by
    unfold mangoldtLogDecayConstant; rw [hf16_eq]; ring
  norm_num only at hid
  rw [hid, Option.some.inj ho] at hprod
  norm_num only at hprod ⊢
  exact hprod

theorem a0Sharp120Iv_sound : Encloses a0Sharp120Iv (mangoldtLogDecayConstantSharp / (10 : ℝ) ^ 120) := by
  have hc := evalA0Sharp120_checked
  unfold evalA0Sharp120 at hc
  dsimp only at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨eSc, heSc, f16, hf16, cSc, hcSc, ho⟩ := hc
  have hln4 : (1 : ℝ) + 2 * Real.log 2 = 1 + Real.log 4 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; norm_num
  have hsq4 : Encloses (NIV.squareN (NIV.add (NIV.ofNat 1) (NIV.mul (NIV.ofNat 2) sharpLogTwo)) 1)
      ((1 + Real.log 4) ^ 2) := by
    have h1 := encloses_squareN (encloses_add (encloses_ofNat 1) (encloses_mul (encloses_ofNat 2) sharpLogTwo_sound)) 1
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at h1
    rwa [hln4] at h1
  have hf16_eq : (Nat.factorial 16 : ℝ) = 20922789888000 := by exact_mod_cast fact16_val_checked
  have heSc' := encloses_div eSharpIv_sound (encloses_ofNat 100000000) heSc
  have hf16' := encloses_frac hf16
  have hcSc' := encloses_squareN (encloses_div (encloses_mul (encloses_ofNat 4000) cSharpIv_sound) (encloses_ofNat 1000000) hcSc) 4
  have hprod := encloses_mul (encloses_mul hsq4 heSc') (encloses_mul hf16' hcSc')
  norm_num only [Nat.cast_ofNat] at hprod
  have hid : (1 + Real.log 4)^2 * (smoothedMangoldtDecayCoefficientSharp / 100000000) *
      ((20922789888000 / 10000000000000000 : ℝ) * (4000 * zetaContourLinearConstantSharp / 1000000) ^ 16) =
      mangoldtLogDecayConstantSharp / (10 : ℝ) ^ 120 := by
    unfold mangoldtLogDecayConstantSharp; rw [hf16_eq]; ring
  norm_num only at hid
  rw [hid, Option.some.inj ho] at hprod
  norm_num only at hprod ⊢
  exact hprod

theorem table3_all_enclosures :
    Encloses kOrigIv zetaLocalRemainderCoefficient ∧
    Encloses kSharpIv zetaLocalRemainderCoefficientSharp ∧
    Encloses bCertIv zetaContourLogConstant ∧
    Encloses cOrigIv zetaContourLinearConstant ∧
    Encloses cSharpIv zetaContourLinearConstantSharp ∧
    Encloses dOrigIv zetaContourQuadraticConstant ∧
    Encloses dSharpIv zetaContourQuadraticConstantSharp ∧
    Encloses eOrigIv smoothedMangoldtDecayCoefficient ∧
    Encloses eSharpIv smoothedMangoldtDecayCoefficientSharp ∧
    Encloses a0Orig133Iv (mangoldtLogDecayConstant / (10 : ℝ) ^ 133) ∧
    Encloses a0Sharp120Iv (mangoldtLogDecayConstantSharp / (10 : ℝ) ^ 120) :=
  ⟨kOrigIv_sound, kSharpIv_sound, bCertIv_sound, cOrigIv_sound, cSharpIv_sound,
   dOrigIv_sound, dSharpIv_sound, eOrigIv_sound, eSharpIv_sound, a0Orig133Iv_sound, a0Sharp120Iv_sound⟩

/-- Certified bounds for `C` (`primeThetaLogDecayConstant`) and `C_sharp`
(`primeThetaLogDecayConstantSharp`), matching Row 7 of Table 3 to 6 digits. -/
theorem primeThetaLogDecayConstant_certified_bounds :
    (3624915 / 1000000 : ℝ) * (10 : ℝ) ^ 134 < primeThetaLogDecayConstant ∧
    primeThetaLogDecayConstant < (3624916 / 1000000 : ℝ) * (10 : ℝ) ^ 134 ∧
    (9962794 / 1000000 : ℝ) * (10 : ℝ) ^ 120 < primeThetaLogDecayConstantSharp ∧
    primeThetaLogDecayConstantSharp < (9962796 / 1000000 : ℝ) * (10 : ℝ) ^ 120 := by
  have ho_lo := a0Orig133Iv_sound.1
  have ho_hi := a0Orig133Iv_sound.2
  have hs_lo := a0Sharp120Iv_sound.1
  have hs_hi := a0Sharp120Iv_sound.2
  norm_num [a0Orig133Iv, a0Sharp120Iv, ivScale] at ho_lo ho_hi hs_lo hs_hi
  have hsqrtO_nn : 0 ≤ Real.sqrt mangoldtLogDecayConstant := Real.sqrt_nonneg _
  have hsqrtO_hi : Real.sqrt mangoldtLogDecayConstant ≤ (2007 / 1000 : ℝ) * (10 : ℝ) ^ 66 * 10 := by
    have hle : mangoldtLogDecayConstant ≤ ((2007 / 1000 : ℝ) * (10 : ℝ) ^ 66 * 10) ^ 2 := by linarith
    have hs := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)] at hs
  have hsqrtS_nn : 0 ≤ Real.sqrt mangoldtLogDecayConstantSharp := Real.sqrt_nonneg _
  have hsqrtS_hi : Real.sqrt mangoldtLogDecayConstantSharp ≤ (1053 / 1000 : ℝ) * (10 : ℝ) ^ 60 := by
    have hle : mangoldtLogDecayConstantSharp ≤ ((1053 / 1000 : ℝ) * (10 : ℝ) ^ 60) ^ 2 := by linarith
    have hs := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)] at hs
  unfold primeThetaLogDecayConstant primeThetaLogDecayConstantSharp
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Quantitative improvement ratio `C / C_sharp > 3.63844 * 10^13` from Theorem 1.4(1). -/
theorem primeThetaLogDecayConstant_reduction_ratio :
    (363844 * 10 ^ 8 : ℝ) * primeThetaLogDecayConstantSharp < primeThetaLogDecayConstant := by
  obtain ⟨hcO_lo, _, _, hcS_hi⟩ := primeThetaLogDecayConstant_certified_bounds
  linarith

end
end JacobsthalFormal
