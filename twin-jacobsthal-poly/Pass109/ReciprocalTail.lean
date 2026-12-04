import Pass109.FiniteMertens
import Subcubic.MertensReciprocalBounds
import Subcubic.ElementaryPrimeSquareTail

namespace Subcubic.Pass109
open Oppermann
open scoped BigOperators

theorem log_product_upper {u z : ℝ} (hu : 2 < u) :
    Real.log (partialMertensProduct u z) ≤ (∑ p ∈ primeWindow u z, 1/(p:ℝ)) + 2/(u-2) := by
  have hb (p : ℕ) (hp : p ∈ primeWindow u z) :
      Real.log ((1-1/(p:ℝ))⁻¹) ≤ 1/(p:ℝ) + 2*(1/(p:ℝ)^2) := by
    have h2 : (2:ℝ) < p := hu.trans_le (mem_primeWindow.mp hp).2.1
    have h := Real.log_le_sub_one_of_pos (mertens_euler_factor_pos (mem_primeWindow.mp hp).1)
    apply h.trans
    have h0 : (p:ℝ) ≠ 0 := by linarith
    rw [show (1-1/(p:ℝ))⁻¹ = (p:ℝ)/(p-1) by field_simp]
    have hpm : (p:ℝ)-1 ≠ 0 := by linarith
    have hleft : (p:ℝ)/((p:ℝ)-1)-1 = 1/((p:ℝ)-1) := by field_simp [hpm]
    have hright : 1/(p:ℝ)+2*(1/(p:ℝ)^2) = ((p:ℝ)+2)/(p:ℝ)^2 := by field_simp [h0]; ring
    rw [hleft,hright]
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    nlinarith
  rw [partialMertensProduct,Real.log_prod _ _ (fun p hp => (mertens_euler_factor_pos (mem_primeWindow.mp hp).1).ne')]
  have h := Finset.sum_le_sum hb
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [show 2/(u-2) = 2*(1/(u-2)) by ring]
  linarith only [h,prime_square_window_elementary (y:=z) hu]

theorem reciprocal_tail {u z R L η : ℝ} (hp : ReciprocalPrimeInput) (hR : 1000 < R)
    (hu : R ≤ u) (hz : u < z) (hL : 0 < L) (hl : L ≤ Real.log R) (he : 0 ≤ η)
    (hc : 5/L^3 + 2/(R-2) ≤ η/(1+η)) :
    partialMertensProduct u z < (1+η)*Real.log z / Real.log u := by
  have hlog := hl.trans (Real.log_le_log (by linarith : 0 < R) hu)
  have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤5) (pow_pos hL 3)
    (pow_le_pow_left₀ hL.le hlog 3)
  have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by linarith : 0<R-2)
    (sub_le_sub_right hu 2)
  have h1 : 0 < 1+η := by linarith
  have hlow := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlow
  have hη : η/(1+η) ≤ Real.log (1+η) := by
    rw [show η/(1+η) = 1-(1+η)⁻¹ by field_simp]
    linarith only [hlow]
  have hpos : 0 < partialMertensProduct u z :=
    Finset.prod_pos (fun p h => mertens_euler_factor_pos (mem_primeWindow.mp h).1)
  have hlu := hL.trans_le hlog
  have hlz := Real.log_pos (show 1 < z by linarith)
  apply (Real.log_lt_log_iff hpos (div_pos (mul_pos h1 hlz) hlu)).mp
  rw [Real.log_div (mul_pos h1 hlz).ne' hlu.ne',Real.log_mul h1.ne' hlz.ne']
  linarith only [log_product_upper (z:=z) (by linarith : 2<u), hp u z (hR.trans_le hu) hz,hb,hd,hc,hη]

end Subcubic.Pass109
