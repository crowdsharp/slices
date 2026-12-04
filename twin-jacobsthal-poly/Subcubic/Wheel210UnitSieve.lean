import Subcubic.Wheel210UnitSubtraction
import Subcubic.Wheel210SelbergSieve

/-! Unit-factor calibration and absorption for the actual sifted count.
The numerical Upsilon estimates remain visible hypotheses. -/
namespace Subcubic
namespace Wheel210
open Oppermann

/-- General absorption at level W^2=L/k, retaining the exact wheel factor. -/
theorem unit_scaled_selberg_bound {S L W U J k γ r : ℝ}
    (hL : 0 < L) (hW : 0 ≤ W) (hU : 0 ≤ U) (hk : 0 < k)
    (hγ : 0 ≤ γ) (hr : 0 < r) (hJ : r < (35/8)*J)
    (hUmax : U ≤ γ*W) (hWsq : W^2 = L/k)
    (hcal : (35*106/64)*γ^2/k ≤ r)
    (hS : S ≤ (8/35)*L/J+(106/35)*(U/J)^2) :
    S < L/((35/8)*J-r) := by
  let K : ℝ := (35/8)*J
  have hK : 0 < K := by dsimp [K]; linarith
  have hsq : U^2 ≤ γ^2*W^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hU hUmax 2
  have herr : (35*106/64)*U^2 ≤ r*L := by
    calc
      _ ≤ (35*106/64)*(γ^2*W^2) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 35*106/64)
      _ = ((35*106/64)*γ^2/k)*L := by rw [hWsq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcal hL.le
  have hmain : (8/35)*L/J+(106/35)*(U/J)^2 ≤ L/K*(1+r/K) := by
    rw [scaled_selberg_identity]
    change L/K+(35*106/64)*(U/K)^2 ≤ L/K*(1+r/K)
    have hdiv := (div_le_div_iff_of_pos_right (sq_pos_of_pos hK)).mpr herr
    convert add_le_add_left hdiv (L/K) using 1 <;> ring
  exact (hS.trans hmain).trans_lt (selberg_error_absorption hL hr hJ)

/-- Exact rational calibration of all three manuscript remainder constants. -/
theorem unit_level_calibration :
    (35*106/64 : ℝ)*(237/1000)^2/(129/20) < 505/1000 ∧
    (35*106/64 : ℝ)*(244/1000)^2/(129/20) < 536/1000 ∧
    (35*106/64 : ℝ)*(3/10)^2/(129/20) < 809/1000 := by norm_num

theorem open_interval_unit_absorbed {A B W z γ r : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1 ≤ W)
    (hγ : 0 ≤ γ) (hr : 0 < r) (hrJ : r < 35/8)
    (hU : selbergUpsilon W ≤ γ*W) (hWsq : W^2 = (B-A)/(129/20))
    (hcal : (35*106/64)*γ^2/(129/20) ≤ r) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/((35/8)*selbergDenominator W z-r) := by
  apply unit_scaled_selberg_bound (sub_pos.mpr hab) (by linarith)
    (selbergUpsilon_nonneg W) (by norm_num : (0 : ℝ) < 129/20) hγ hr _ hU hWsq hcal
    (open_interval_selberg_upper hA hab hW)
  have := selbergDenominator_one_le (z := z) hW
  linarith

theorem open_interval_unit_absorbed_505 {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1 ≤ W)
    (hU : selbergUpsilon W ≤ (237/1000)*W) (hWsq : W^2 = (B-A)/(129/20)) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/((35/8)*selbergDenominator W z-505/1000) := by
  exact open_interval_unit_absorbed hA hab hW (by norm_num) (by norm_num)
    (by norm_num) hU hWsq unit_level_calibration.1.le

theorem open_interval_unit_absorbed_536 {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1 ≤ W)
    (hU : selbergUpsilon W ≤ (244/1000)*W) (hWsq : W^2 = (B-A)/(129/20)) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/((35/8)*selbergDenominator W z-536/1000) := by
  exact open_interval_unit_absorbed hA hab hW (by norm_num) (by norm_num)
    (by norm_num) hU hWsq unit_level_calibration.2.1.le

theorem open_interval_unit_absorbed_809 {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1 ≤ W)
    (hU : selbergUpsilon W ≤ (3/10)*W) (hWsq : W^2 = (B-A)/(129/20)) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/((35/8)*selbergDenominator W z-809/1000) := by
  exact open_interval_unit_absorbed hA hab hW (by norm_num) (by norm_num)
    (by norm_num) hU hWsq unit_level_calibration.2.2.le

/-- Actual open-interval sifted count with the split Phi denominator.
This is conditional on the stated full-J, Upsilon and cumulative-prime bounds. -/
theorem open_interval_unitPhi_upper_of_prefix {A B W z V c C γ r : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 15 ≤ W) (hz : 100000 ≤ z)
    (hWz : W < z^2) (hV : 0 ≤ V) (hγ : 0 ≤ γ) (hr : 0 < r)
    (hU : selbergUpsilon W ≤ γ*W) (hWsq : W^2 = (B-A)/(129/20))
    (hcal : (35*106/64)*γ^2/(129/20) ≤ r)
    (hlower : Real.log W+c ≤ (35/8)*fullSelbergDenominator W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100)
    (hprefix : ∀ t : ℝ, z ≤ t →
      |VariationAbel.primeReciprocalPrefix t - Real.log (Real.log t) - C| ≤
        V / (2 * (Real.log t)^3))
    (hpos : 0 < unitPhiLower W z V c-r) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/(unitPhiLower W z V c-r) := by
  have hl := conditioned_unitPhi_lower_of_prefix hW hz hWz hV hlower hsmall hlarge hprefix
  have hs := unit_scaled_selberg_bound (sub_pos.mpr hab) (by linarith : 0 ≤ W)
    (selbergUpsilon_nonneg W) (by norm_num : (0 : ℝ) < 129/20) hγ hr
    (by linarith : r < (35/8)*selbergDenominator W z) hU hWsq hcal
    (open_interval_selberg_upper (z := z) hA hab (by linarith : 1 ≤ W))
  exact hs.trans_le (div_le_div_of_nonneg_left (by linarith : 0 ≤ B-A) hpos (by linarith))

end Wheel210
end Subcubic
