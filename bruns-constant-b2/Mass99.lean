import BinSum99
import Pass90H6Final

namespace TwinBrunSieve.Certificate99
open Certificate76 Certificate90Fourier
open scoped BigOperators
private theorem small_error {u : ℝ} (hu : 10000^5≤u) : |actualSieveError u|≤1/100000 := by
  have hu0 : 0<u := by linarith only [hu]
  have h : 10000^2 ≤ u^(2/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Real.rpow_nonneg hu0.le _)
    rw [← Real.rpow_mul_natCast hu0.le]
    norm_num
    nlinarith only [sq_nonneg (u-10000^5),hu]
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10000^2) h
  have hE := Certificate90H6.uniform_decay hu0
  rw [Real.rpow_neg hu0.le,← one_div] at hE
  linarith only [hInv,hE]

private theorem log_gap {i : ℕ} : 1/((i:ℝ)+2) ≤ Real.log (binUpper i)-Real.log (binLower i) := by
  have hp : 0<(i:ℝ)+2 := by positivity
  have hp' : 0<(i:ℝ)+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hp' hp)
  rw [Real.log_div hp'.ne' hp.ne'] at h
  have he : ((i:ℝ)+1)/(i+2)=1-1/(i+2) := by field_simp; ring
  unfold binUpper binLower
  rw [Real.log_div hp.ne' (by norm_num), Real.log_div hp'.ne' (by norm_num)]
  linarith only [h,he]

theorem finite_band_mass {Q : ℝ} (hQ : 10^23≤Q) (hlog : 3≤Real.log Q) {i : ℕ} (hi : i<511) :
    actualSieveA2*(2*Real.log Q-9/2)/((i:ℝ)+2) ≤
      (fiveRoughJ (binUpper i*Q):ℝ)-(fiveRoughJ (binLower i*Q):ℝ) := by
  let a := binLower i
  let b := binUpper i
  have h0 : 0<Q := by linarith only [hQ]
  have hamin : 1/512≤a := by dsimp [a,binLower]; have := Nat.cast_nonneg (α:=ℝ) i; linarith
  have hbmin : 1/512≤b := by dsimp [b,binUpper]; have := Nat.cast_nonneg (α:=ℝ) i; linarith
  have ha : 0<a := by linarith
  have hb : 0<b := by linarith
  have hsize {c : ℝ} (hc : 1/512≤c) : 10000^5≤c*Q := by
    exact le_trans (by norm_num : (10000:ℝ)^5≤1/512*10^23)
      (mul_le_mul hc hQ (by norm_num) (by linarith))
  have hL {c : ℝ} (hc : 1/512≤c) : -(624:ℝ)/100≤Real.log c := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<1/512) hc
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub,
      show (512:ℝ)=2^9 by norm_num,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_lt_d9]
  have hA := Certificate90.manuscript_quadratic_coefficient.1
  have he : actualSieveA1=actualSieveA2*Certificate72.etaRatio := by
    change actualSieveA1=actualSieveA2*(actualSieveA1/actualSieveA2)
    field_simp [laurent_leading_coefficient_pos.ne']
  let l := Real.log Q
  let d := Real.log b-Real.log a
  have hgap : 1/((i:ℝ)+2) ≤ d := log_gap
  have hd0 : 0≤d := (by positivity : (0:ℝ)≤1/((i:ℝ)+2)).trans hgap
  have hc : 2*l-43/10 ≤ 2*l+Real.log b+Real.log a+Certificate72.etaRatio := by
    have hab := add_le_add (hL (c:=b) hbmin) (hL (c:=a) hamin)
    have hab' := add_le_add hab Certificate74.eta_ratio_v31.1.le
    have hc' : -43/10 ≤ Real.log b+Real.log a+Certificate72.etaRatio :=
      (by norm_num : (-43/10:ℝ) ≤ -(624:ℝ)/100 + -(624:ℝ)/100 +818143851/10^8).trans hab'
    linarith only [hc']
  have hprod := mul_le_mul hgap hc (by dsimp [l]; linarith only [hlog]) hd0
  have hh := mul_le_mul_of_nonneg_left hprod (show 0≤actualSieveA2 from laurent_leading_coefficient_pos.le)
  have hrem := sub_le_sub (abs_le.mp (small_error (hsize hamin))).2 (abs_le.mp (small_error (hsize hbmin))).1
  have hi' : (i:ℝ)+2≤512 := by exact_mod_cast (show i+2≤512 by omega)
  have his : 2/100000≤actualSieveA2*(1/5)/((i:ℝ)+2) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hi',hA]
  have ht (v : ℝ) : (fiveRoughJ v:ℝ) = actualSieveError v+actualSievePolynomialAt v := by unfold actualSieveError; ring
  change _ ≤ (fiveRoughJ (b*Q):ℝ)-(fiveRoughJ (a*Q):ℝ)
  rw [ht,ht (a*Q),actualSievePolynomialAt_coefficients,actualSievePolynomialAt_coefficients,
    Real.log_mul hb.ne' h0.ne',Real.log_mul ha.ne' h0.ne',he]
  dsimp only [l,d] at hh
  simp only [div_eq_mul_inv] at hh his ⊢
  linarith only [hh,hrem,his]

end TwinBrunSieve.Certificate99
