import TwinJacobsthal.Pass99VTail
import TwinJacobsthal.SieveProductEndpoints

open Goldbach.ArithmeticSupports
namespace TwinJacobsthal.Pass99
noncomputable section

theorem V_twin_factor_tail_inclusive {z : ℝ} (hz : 32 ≤ z) :
    let R := sieveVInclusive z/(12*(mertensPartialProduct (⌊z⌋₊+1))^2)
    0 ≤ R-twinPrimeConstant ∧ R-twinPrimeConstant ≤ R*6/(z*Real.log z) := by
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
  have hp : 0 ≤ sieveVInclusive z/(12*(mertensPartialProduct N)^2)*6 := by
    rw [← hs]
    have := sieveV_pos (N:ℝ)
    positivity
  exact ⟨h.1,h.2.trans (div_le_div_of_nonneg_left hp (mul_pos (by linarith) (Real.log_pos (by linarith))) hn)⟩

private theorem tiny_ratio {z R : ℝ} (hz : 200000 ≤ z) (hR : 0 ≤ R)
    (h : R-twinPrimeConstant ≤ R*6/(z*Real.log z)) :
    R-twinPrimeConstant ≤ R/400000 := by
  have hlog := band_log_ge_twelve_of_180k (by linarith : (180000:ℝ) ≤ z)
  have hden : 2400000 ≤ z*Real.log z :=
    calc (2400000:ℝ) = 200000*12 := by norm_num
         _ ≤ _ := mul_le_mul hz hlog (by norm_num) (by linarith)
  exact h.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<2400000) hden).trans_eq (by ring))

theorem V_twin_factor_200000 {z : ℝ} (hz : 200000 ≤ z) :
    let R := sieveV z/(12*(mertensProduct z)^2)
    let I := sieveVInclusive z/(12*(mertensPartialProduct (⌊z⌋₊+1))^2)
    (0 ≤ R-twinPrimeConstant ∧ R-twinPrimeConstant ≤ R/400000) ∧
      (0 ≤ I-twinPrimeConstant ∧ I-twinPrimeConstant ≤ I/400000) := by
  have h := V_twin_factor_tail (by linarith : 32 ≤ z)
  have i := V_twin_factor_tail_inclusive (by linarith : 32 ≤ z)
  have hpos := twinPrimeConstant_pos
  dsimp only at h i ⊢
  exact ⟨⟨h.1,tiny_ratio hz (by linarith [h.1]) h.2⟩,⟨i.1,tiny_ratio hz (by linarith [i.1]) i.2⟩⟩

end
end TwinJacobsthal.Pass99
