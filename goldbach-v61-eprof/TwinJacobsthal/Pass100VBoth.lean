import TwinJacobsthal.Pass100VTail
import TwinJacobsthal.TwinConstantNumerics
open Goldbach.ArithmeticSupports
namespace TwinJacobsthal.Pass100
noncomputable section
theorem V_twin_factor_tail {z : ℝ} (hz : 32 ≤ z) :
    let R := sieveV z/(12*(mertensProduct z)^2)
    0 ≤ R-twinPrimeConstant ∧ R-twinPrimeConstant ≤ R*3/(z*Real.log z) := by
  dsimp only
  rw [sieveV_normalized_eq_twin_partial (by linarith)]
  have hNz := Nat.le_ceil z
  have hN : 32 ≤ ⌈z⌉₊ := by exact_mod_cast hz.trans hNz
  have hden := mul_le_mul hNz (Real.log_le_log (by linarith) hNz)
    (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  exact ⟨sub_nonneg.mpr (twinPrimeConstant_partial_bounds (N:=⌈z⌉₊) (by omega)).2,
    (tail_three hN).trans (div_le_div_of_nonneg_left
      (by have := twinPrimePartialProduct_pos ⌈z⌉₊; positivity)
      (mul_pos (by linarith) (Real.log_pos (by linarith))) hden)⟩

theorem V_twin_factor_tail_inclusive {z : ℝ} (hz : 32 ≤ z) :
    let R := sieveVInclusive z/(12*(mertensPartialProduct (⌊z⌋₊+1))^2)
    0 ≤ R-twinPrimeConstant ∧ R-twinPrimeConstant ≤ R*3/(z*Real.log z) := by
  let N := ⌊z⌋₊+1
  have hN : z ≤ (N:ℝ) := by
    simpa [N] using (Nat.lt_floor_add_one z).le
  have h := V_twin_factor_tail (hz.trans hN)
  change 0 ≤ sieveVInclusive z/(12*(mertensPartialProduct N)^2)-twinPrimeConstant ∧ _
  have hs : sieveV (N:ℝ) = sieveVInclusive z := by change sieveVPartialProduct ⌈(N:ℝ)⌉₊ = sieveVPartialProduct N; simp
  have hm : mertensProduct (N:ℝ) = mertensPartialProduct N := by simp [mertensProduct]
  dsimp only at h
  rw [hs,hm] at h
  have hn := mul_le_mul hN (Real.log_le_log (by linarith) hN) (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  have hp : 0 ≤ sieveVInclusive z/(12*(mertensPartialProduct N)^2)*3 := by
    rw [← hs]
    have := sieveV_pos (N:ℝ)
    positivity
  exact ⟨h.1,h.2.trans (div_le_div_of_nonneg_left hp (mul_pos (by linarith) (Real.log_pos (by linarith))) hn)⟩

private theorem tiny_ratio {z R : ℝ} (hz : 200000 ≤ z) (hR : 0 ≤ R)
    (h : R-twinPrimeConstant ≤ R*3/(z*Real.log z)) :
    R-twinPrimeConstant ≤ R/800000 := by
  have hlog := band_log_ge_twelve_of_180k (by linarith : (180000:ℝ) ≤ z)
  have hden : 2400000 ≤ z*Real.log z :=
    calc (2400000:ℝ) = 200000*12 := by norm_num
         _ ≤ _ := mul_le_mul hz hlog (by norm_num) (by linarith)
  exact h.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<2400000) hden).trans_eq (by ring))

theorem V_twin_factor_200000 {z : ℝ} (hz : 200000 ≤ z) :
    let R := sieveV z/(12*(mertensProduct z)^2)
    let I := sieveVInclusive z/(12*(mertensPartialProduct (⌊z⌋₊+1))^2)
    (0 ≤ R-twinPrimeConstant ∧ R-twinPrimeConstant ≤ R/800000) ∧
      (0 ≤ I-twinPrimeConstant ∧ I-twinPrimeConstant ≤ I/800000) := by
  have h := V_twin_factor_tail (by linarith : 32 ≤ z)
  have i := V_twin_factor_tail_inclusive (by linarith : 32 ≤ z)
  have hpos := twinPrimeConstant_pos
  dsimp only at h i ⊢
  exact ⟨⟨h.1,tiny_ratio hz (by linarith [h.1]) h.2⟩,⟨i.1,tiny_ratio hz (by linarith [i.1]) i.2⟩⟩

theorem twin_constant_lower : (6601584/10000000:ℝ) ≤ twinPrimeConstant := by
  have hp := twinPrimePartialProduct_40000_enclosure.1
  have h := tail_three (N:=40000) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  have hl : (1039/100:ℝ) ≤ Real.log 40000 := by
    have he := Real.log_le_log (by norm_num : (0:ℝ)<2^15) (by norm_num : (2:ℝ)^15≤40000)
    rw [Real.log_pow] at he
    norm_num only [Nat.cast_ofNat] at he
    linarith [Real.log_two_gt_d9]
  have hden : (415600:ℝ) ≤ 40000*Real.log 40000 := by linarith
  have hlim := div_le_div_of_nonneg_left
    (show 0 ≤ twinPrimePartialProduct 40000*3 by have := twinPrimePartialProduct_pos 40000; positivity)
    (by norm_num : (0:ℝ)<415600) hden
  linarith only [h.trans hlim,hp]


end
end TwinJacobsthal.Pass100
