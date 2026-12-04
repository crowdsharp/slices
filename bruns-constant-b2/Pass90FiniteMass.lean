import Pass90FiniteGain
import Pass90H6Final

namespace TwinBrunSieve.Certificate90Fourier
open Certificate76
open scoped BigOperators
private theorem small_error {u : ℝ} (hu : 2000^5≤u) : |actualSieveError u|≤1/10000 := by
  have hu0 : 0<u := by linarith only [hu]
  have h : 2000^2 ≤ u^(2/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Real.rpow_nonneg hu0.le _)
    rw [← Real.rpow_mul_natCast hu0.le]
    norm_num
    nlinarith only [sq_nonneg (u-2000^5),hu]
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2000^2) h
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

theorem finite_band_mass {Q : ℝ} (hQ : 10^19≤Q) (hlog : 2≤Real.log Q) {i : ℕ} (hi : i<255) :
    actualSieveA2*(2*Real.log Q-4)/((i:ℝ)+2) ≤
      (fiveRoughJ (binUpper i*Q):ℝ)-(fiveRoughJ (binLower i*Q):ℝ) := by
  let a := binLower i
  let b := binUpper i
  have h0 : 0<Q := by linarith only [hQ]
  have hamin : 1/256≤a := by dsimp [a,binLower]; have := Nat.cast_nonneg (α:=ℝ) i; linarith
  have hbmin : 1/256≤b := by dsimp [b,binUpper]; have := Nat.cast_nonneg (α:=ℝ) i; linarith
  have ha : 0<a := by linarith
  have hb : 0<b := by linarith
  have hsize {c : ℝ} (hc : 1/256≤c) : 2000^5≤c*Q := by
    exact le_trans (by norm_num : (2000:ℝ)^5≤1/256*10^19)
      (mul_le_mul hc hQ (by norm_num) (by linarith))
  have hL {c : ℝ} (hc : 1/256≤c) : -(555:ℝ)/100≤Real.log c := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<1/256) hc
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub,
      show (256:ℝ)=2^8 by norm_num,Real.log_pow] at h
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
  have hc : 2*l-3 ≤ 2*l+Real.log b+Real.log a+Certificate72.etaRatio := by
    have hab := add_le_add (hL (c:=b) hbmin) (hL (c:=a) hamin)
    have hab' := add_le_add hab Certificate74.eta_ratio_v31.1.le
    have hc' : -3 ≤ Real.log b+Real.log a+Certificate72.etaRatio :=
      (by norm_num : (-3:ℝ) ≤ -(555:ℝ)/100 + -(555:ℝ)/100 +818143851/10^8).trans hab'
    linarith only [hc']
  have hprod := mul_le_mul hgap hc (by dsimp [l]; linarith only [hlog]) hd0
  have hh := mul_le_mul_of_nonneg_left hprod (show 0≤actualSieveA2 from laurent_leading_coefficient_pos.le)
  have hrem := sub_le_sub (abs_le.mp (small_error (hsize hamin))).2 (abs_le.mp (small_error (hsize hbmin))).1
  have hi' : (i:ℝ)+2≤256 := by exact_mod_cast (show i+2≤256 by omega)
  have his : 2/10000≤actualSieveA2/((i:ℝ)+2) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hi',hA]
  have ht (v : ℝ) : (fiveRoughJ v:ℝ) = actualSieveError v+actualSievePolynomialAt v := by unfold actualSieveError; ring
  change _ ≤ (fiveRoughJ (b*Q):ℝ)-(fiveRoughJ (a*Q):ℝ)
  rw [ht,ht (a*Q),actualSievePolynomialAt_coefficients,actualSievePolynomialAt_coefficients,
    Real.log_mul hb.ne' h0.ne',Real.log_mul ha.ne' h0.ne',he]
  dsimp only [l,d] at hh
  simp only [div_eq_mul_inv] at hh his ⊢
  linarith only [hh,hrem,his]

theorem finite_extra_lower {Q : ℝ} (hQ : 10^19≤Q) (hl : 2≤Real.log Q) :
    (438/1000)*actualSieveA2*(2*Real.log Q-4) ≤ finiteExtraMass Q := by
  let B := actualSieveA2*(2*Real.log Q-4)
  have hB : 0≤B := mul_nonneg laurent_leading_coefficient_pos.le (by linarith)
  have hc := congrArg (fun n : ℕ => (n:ℝ)) finite_codes_total
  push_cast at hc
  have hsum : 438/1000 ≤ ∑ i ∈ Finset.range 255, (finiteCode (i+2):ℝ)/10^9 := by
    rw [← Finset.sum_div,hc]; norm_num
  calc
    _ = (438/1000)*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hB
    _ = ∑ i ∈ Finset.range 255, (finiteCode (i+2):ℝ)/10^9*B := Finset.sum_mul ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (finite_band_mass hQ hl (Finset.mem_range.mp hi))
        (show 0≤finiteGain (i+2) by unfold finiteGain; positivity)
      apply le_trans _ h
      apply le_of_eq
      change _ = finiteGain (i+2)*(B/((i:ℝ)+2))
      unfold finiteGain; push_cast; field_simp; ring
end TwinBrunSieve.Certificate90Fourier
