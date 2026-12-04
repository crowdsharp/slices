import Pass74Quadrature
import Pass73Eta

namespace TwinBrunSieve.Certificate74
open BrunTitchmarsh JacobsthalFormal JacobsthalLean MeasureTheory intervalIntegral
attribute [local irreducible] primePowerCorrection

/-- Abel quadrature including the initial 51-unit interval and the infinite remainder. -/
theorem prime_tail_upper : weightedPrimeCorrectionTail 3001999 < (582566:ℝ)/10^12 := by
  have hl := encloses_sharpLogPosNat
    (by decide +kernel : sharpLogPosNat 3001999 = some (⟨14914788958064229170,14914788958064230537⟩ : NIV))
  norm_num [Encloses,ivScale] at hl
  have hn := weightedPrimeTail_near_integral_le 3001999 (by norm_num : (1 : ℝ)<3001999)
    (b := 3002050) (by norm_num)
  have nearBound : (∫ t in (3001999:ℝ)..(3001999:ℝ)+51, weightedPrimeTailIntegrand 3001999 t)
      ≤ (1:ℝ)/10^12 := by
    norm_num [weightedPrimeTailLogMajorant] at hn ⊢
    linarith [hl.2]
  have hc : (∫ t in ((3001999:ℝ)+51)..(786956025856:ℝ), weightedPrimeTailIntegrand 3001999 t)
      ≤ (582559852523:ℝ)/1000000000000000000 := by
    convert refined_quadrature using 1 <;> norm_num
  have h := primeTail_quadrature_upper47 3001999 (by norm_num) (T := 786956025856)
    (by norm_num) (by norm_num) nearBound hc
  norm_num at h
  linarith only [h]

theorem selberg_eta_upper : selbergEta 1 < (13325825252468:ℝ)/10^13 := by
  have h : (∑' p : Nat.Primes, Real.log (p : ℕ)/((p:ℝ)*((p:ℝ)-1)))-primePowerCorrection 3001999 <
      (582566:ℝ)/10^12 := by
    rw [mertensWeightedCorrection_tsum_primes47]
    simpa only [weightedPrimeCorrectionTail,Nat.floor_natCast,Nat.floor_ofNat] using prime_tail_upper
  have he : selbergEta 1 = Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, Real.log (p : ℕ)/((p:ℝ)*((p:ℝ)-1)) := by simp [selbergEta]
  linarith only [he,h,euler_gamma_bounds47.2,primeLogPrefixBounds47_3001999.2]

theorem eta_ratio_upper : Certificate72.etaRatio < (8181440847:ℝ)/10^9 := by
  rw [Certificate73.eta_identity]
  have a := precisionLogRows_sound ⟨0,by decide⟩
  change (693147180559/1000000000000:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 693147180560/1000000000000 at a
  have b := precisionLogRows_sound ⟨1,by decide⟩
  change (1098612288664/1000000000000:ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1098612288669/1000000000000 at b
  linarith only [selberg_eta_upper,a.2,b.2]

theorem eta_ratio_v31 : (818143851:ℝ)/10^8 < Certificate72.etaRatio ∧
    Certificate72.etaRatio < (818144085:ℝ)/10^8 := by
  constructor <;> linarith only [Certificate73.eta_ratio_enclosure.1,eta_ratio_upper]
end TwinBrunSieve.Certificate74
