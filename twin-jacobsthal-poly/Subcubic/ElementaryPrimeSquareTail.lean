import Subcubic.FullSquareLoss
import Subcubic.RankinEndpointLogs
import Mathlib.Analysis.PSeries

/-! Elementary integer-tail bounds replace the external prime-square estimate.
The prime-counting bound remains explicit where it is used. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem prime_square_window_elementary {z y : ℝ} (hz : 2 < z) :
    (∑ p ∈ primeWindow z y, 1/(p : ℝ)^2) ≤ 1/(z-2) := by
  classical
  let k : ℕ := Nat.floor (z-1)
  let n : ℕ := max k (Nat.ceil y)
  have hk : 1 ≤ k := by
    apply Nat.le_floor
    norm_num
    linarith
  have hkz : (k : ℝ) ≤ z-1 := Nat.floor_le (by linarith : 0 ≤ z-1)
  have hzk : z-2 ≤ (k : ℝ) := by
    have h := Nat.lt_floor_add_one (z-1)
    change z-1 < (k : ℝ)+1 at h
    linarith only [h]
  have hsub : primeWindow z y ⊆ Finset.Ioc k n := by
    intro p hp
    obtain ⟨_, hpz, hpy⟩ := mem_primeWindow.mp hp
    apply Finset.mem_Ioc.mpr
    constructor
    · exact_mod_cast (show (k : ℝ) < p by linarith only [hkz, hpz])
    · have hpc : p ≤ Nat.ceil y := by exact_mod_cast hpy.le.trans (Nat.le_ceil y)
      exact hpc.trans (le_max_right _ _)
  have hs : (∑ p ∈ primeWindow z y, 1/(p : ℝ)^2) ≤
      ∑ p ∈ Finset.Ioc k n, ((p : ℝ)^2)⁻¹ := by
    simp only [one_div]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have ht := sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : k ≠ 0) (le_max_left k (Nat.ceil y))
  have hkn : (k : ℝ)⁻¹-(n : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ :=
    sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hi : (k : ℝ)⁻¹ ≤ 1/(z-2) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by linarith : 0 < z-2) hzk
  exact hs.trans (ht.trans (hkn.trans hi))

theorem elementary_log_over_shift {z : ℝ} (hz : 100000 ≤ z) :
    8*Real.log z ≤ (z-2)/1000 := by
  have hzp : 0 < z := by linarith only [hz]
  have h := Real.log_le_sub_one_of_pos (div_pos hzp (by norm_num : (0 : ℝ) < 100000))
  rw [Real.log_div hzp.ne' (by norm_num : (100000 : ℝ) ≠ 0)] at h
  have hb := rankin_log_cutoff_bounds.2
  linarith only [h, hb, hz]

theorem elementary_square_coefficient {X a : ℝ} (hX : 1 < X)
    (ha : (1/8 : ℝ) ≤ a) (hz : 100000 ≤ X^a) :
    1/(X^a-2) ≤ (1/1000)/Real.log X := by
  have hl := Real.log_pos hX
  have hp : 0 < X := by linarith only [hX]
  have hh := elementary_log_over_shift hz
  rw [Real.log_rpow hp] at hh
  have hm := mul_le_mul_of_nonneg_right ha hl.le
  apply (div_le_div_iff₀ (by linarith only [hz] : 0 < X^a-2) hl).mpr
  nlinarith only [hh, hm]

theorem elementary_odd_card_upper {X U : ℝ} (hX : 1 ≤ X) (hL : (10^6 : ℝ) ≤ U-X) :
    ((oddRealInterval X U).card : ℝ) ≤ (501/1000)*(U-X) := by
  have h := (abs_le.mp (oddRealInterval_card_error hX (by linarith : 2 ≤ U-X))).2
  linarith only [h, hL]

theorem elementary_full_square_loss_from_divisibility
    (hpi : PrimeCountingInput)
    {A : Finset ℕ} {z U K : ℝ} (hU : 1 < U) (hz : 2 < z) (hK : 0 ≤ K)
    (hpos : ∀ a ∈ A, 0 < a) (hmax : ∀ a ∈ A, (a : ℝ) < U)
    (hdiv : ∀ p ∈ primeWindow z (Real.sqrt U),
      ((divisibleSet A (p^2)).card : ℝ) < K/(p : ℝ)^2+1) :
    (∑ p ∈ primeSquareWindow z U, ((divisibleSet A (p^2)).card : ℝ)) <
      K*(1/(z-2))+
      Real.sqrt U/Real.log (Real.sqrt U)*(1+3/(2*Real.log (Real.sqrt U))) := by
  rw [full_square_loss_eq_strict (by linarith : 0 ≤ U) hpos hmax]
  have hsqrt : 1 < Real.sqrt U := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hU
  have hsum := Finset.sum_le_sum (fun p hp => (hdiv p hp).le)
  have hid : (∑ p ∈ primeWindow z (Real.sqrt U), (K/(p : ℝ)^2+1)) =
      K*(∑ p ∈ primeWindow z (Real.sqrt U), 1/(p : ℝ)^2)+
        (primeWindow z (Real.sqrt U)).card := by
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, one_mul, ← Finset.mul_sum]
    simp
  rw [hid] at hsum
  have hp := mul_le_mul_of_nonneg_left (prime_square_window_elementary (y := Real.sqrt U) hz) hK
  have hc := prime_window_count_bound hpi (z := z) hsqrt
  linarith only [hsum, hp, hc]

end Subcubic
