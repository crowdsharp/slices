import Subcubic.MertensUnitPrimeBounds
import Subcubic.Wheel210UnitSieve

/-! Complete constant-error Phi/sifted-count assembly from the existing
partial-Mertens input. Full-J and Upsilon numerical estimates remain explicit. -/
namespace Subcubic
namespace Wheel210
open Oppermann
open scoped BigOperators

noncomputable def mertensUnitSplitBudget (W z ε : ℝ) : ℝ :=
  mertensUnitLogBudget W z (273/100) ε+
    (329/200)*(Real.log 200/Real.log (max z (W/200))+ε)+unitLogWeight W (35/8) z/99999

noncomputable def mertensUnitPhiLower (W z ε c : ℝ) : ℝ :=
  let L := Real.log z
  let u := Real.log W/L
  let v := max 1 u
  quotientPhi u*L+c-(273/100)*Real.log v-
    (329/200)*(Real.log 200/Real.log (max z (W/200))+ε)-
    ((v-1)*L+273/100)*ε-((v-1)*L+35/8)/99999

/-- The finite cofactor/correction assembly is independent of how its two
prime estimates were obtained. -/
theorem unit_subtraction_of_prime_bounds {W z M T : ℝ}
    (hz : 100000 ≤ z) (hzW : z ≤ W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100)
    (hmain : (∑ q ∈ largePrimes W z, unitLogWeight W (273/100) q/q) ≤ M)
    (htail : (∑ q ∈ (largePrimes W z).filter (fun q : ℕ => W/200 < (q : ℝ)), 1/(q : ℝ)) ≤ T) :
    (35/8)*(∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹*fullSelbergDenominator (W/q)) ≤
      M+(329/200)*T+unitLogWeight W (35/8) z/99999 := by
  classical
  have hz1 : 1 < z := by linarith
  have hsum := Finset.sum_le_sum (s := largePrimes W z)
    (fun q hq => unit_split_reciprocal_pointwise hz1 hzW hsmall hlarge hq)
  rw [← Finset.mul_sum] at hsum
  have he : (∑ q ∈ largePrimes W z,
      ((unitLogWeight W (273/100) q + if W/200 < (q : ℝ) then 329/200 else 0)/q +
        unitLogWeight W (35/8) z/((q : ℝ)*(q-1)))) =
      (∑ q ∈ largePrimes W z, unitLogWeight W (273/100) q/q) +
        (329/200)*(∑ q ∈ (largePrimes W z).filter (fun q : ℕ => W/200 < (q : ℝ)), 1/(q : ℝ)) +
        unitLogWeight W (35/8) z*(∑ q ∈ largePrimes W z, 1/((q : ℝ)*(q-1))) := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> ring
  rw [he] at hsum
  have ht := mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 329/200)
  have hc := mul_le_mul_of_nonneg_left (large_prime_reciprocal_correction
    (by linarith : 0 ≤ W) hz).le (unitLogWeight_pos (by linarith : 0 < z) hzW
      (by norm_num : (0 : ℝ) < 35/8)).le
  exact hsum.trans (add_le_add (add_le_add hmain ht) (by simpa only [mul_one_div] using hc))

theorem mertens_unit_subtraction_upper {W z ε : ℝ}
    (hmertens : PartialMertensInput 100000 ε) (hε : 0 ≤ ε)
    (hz : 100000 ≤ z) (hzW : z ≤ W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100) :
    (35/8)*(∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹*fullSelbergDenominator (W/q)) ≤
      mertensUnitSplitBudget W z ε := by
  exact unit_subtraction_of_prime_bounds hz hzW hsmall hlarge
    (mertens_unit_log_prime_closed hmertens hε hz hzW (by norm_num : (0 : ℝ) < 273/100))
    (mertens_split_tail_reciprocal_bound hmertens hε hz hzW)

theorem mertensUnitPhiLower_eq_subtraction {W z ε c : ℝ} (hz : 1 < z) (hzW : z ≤ W) :
    mertensUnitPhiLower W z ε c = Real.log W+c-mertensUnitSplitBudget W z ε := by
  have hL := Real.log_pos hz
  have hLW := Real.log_pos (hz.trans_le hzW)
  have hu : 1 ≤ Real.log W/Real.log z :=
    (one_le_div hL).mpr (Real.log_le_log (by linarith : 0 < z) hzW)
  dsimp only [mertensUnitPhiLower, mertensUnitSplitBudget, mertensUnitLogBudget, unitLogWeight]
  rw [max_eq_right hu, quotientPhi_eq_upper hu, Real.log_div hLW.ne' hL.ne']
  ring_nf
  field_simp [hL.ne']
  <;> ring

theorem mertensUnitPhiLower_le_full_of_lt {W z ε c : ℝ}
    (hW : 1 < W) (hz : 1 < z) (hWz : W < z) (hε : 0 ≤ ε) :
    mertensUnitPhiLower W z ε c ≤ Real.log W+c := by
  have hL := Real.log_pos hz
  have hu : Real.log W/Real.log z ≤ 1 :=
    (div_le_one hL).mpr (Real.log_le_log (by linarith : 0 < W) hWz.le)
  have ha : 1 < max z (W/200) := hz.trans_le (le_max_left _ _)
  have hLa := Real.log_pos ha
  have h200 : 0 ≤ Real.log (200 : ℝ) := Real.log_nonneg (by norm_num)
  have htail : 0 ≤ (329/200 : ℝ)*(Real.log 200/Real.log (max z (W/200))+ε) := by positivity
  dsimp only [mertensUnitPhiLower]
  rw [max_eq_left hu, quotientPhi_eq_self hu, Real.log_one]
  have he : Real.log W/Real.log z*Real.log z = Real.log W := div_mul_cancel₀ _ hL.ne'
  simp only [sub_self, zero_mul, zero_add, mul_zero, sub_zero, he]
  linarith only [htail,hε]

/-- The entire Phi lower-bound step now uses the retained Mertens input.
The constant-error formula differs from the shrinking-error formula. -/
theorem conditioned_mertensUnitPhi_lower {W z ε c : ℝ}
    (hmertens : PartialMertensInput 100000 ε) (hε : 0 ≤ ε)
    (hW : 15 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2)
    (hlower : Real.log W+c ≤ (35/8)*fullSelbergDenominator W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100) :
    mertensUnitPhiLower W z ε c ≤ (35/8)*selbergDenominator W z := by
  by_cases h : W < z
  · rw [selbergDenominator_eq_full_of_lt (by linarith : 0 ≤ W) h]
    exact (mertensUnitPhiLower_le_full_of_lt (by linarith) (by linarith) h hε).trans hlower
  · rw [mertensUnitPhiLower_eq_subtraction (by linarith : 1 < z) (le_of_not_gt h),
      selbergDenominator_one_large_prime (by linarith : 0 ≤ W) (by linarith : 7 < z) hWz]
    have hs := mertens_unit_subtraction_upper hmertens hε hz (le_of_not_gt h) hsmall hlarge
    linarith only [hlower,hs]

/-- Actual sifted-count bound with no additional prime-prefix or shrinking
reciprocal input. Full-J, Upsilon, calibration and positivity stay explicit. -/
theorem open_interval_mertensUnitPhi_upper {A B W z ε c γ r : ℝ}
    (hmertens : PartialMertensInput 100000 ε) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hab : A < B) (hW : 15 ≤ W) (hz : 100000 ≤ z)
    (hWz : W < z^2) (hγ : 0 ≤ γ) (hr : 0 < r)
    (hU : selbergUpsilon W ≤ γ*W) (hWsq : W^2 = (B-A)/(129/20))
    (hcal : (35*106/64)*γ^2/(129/20) ≤ r)
    (hlower : Real.log W+c ≤ (35/8)*fullSelbergDenominator W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100)
    (hpos : 0 < mertensUnitPhiLower W z ε c-r) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/(mertensUnitPhiLower W z ε c-r) := by
  have hl := conditioned_mertensUnitPhi_lower hmertens hε hW hz hWz hlower hsmall hlarge
  have hs := unit_scaled_selberg_bound (sub_pos.mpr hab) (by linarith : 0 ≤ W)
    (selbergUpsilon_nonneg W) (by norm_num : (0 : ℝ) < 129/20) hγ hr
    (by linarith : r < (35/8)*selbergDenominator W z) hU hWsq hcal
    (open_interval_selberg_upper (z := z) hA hab (by linarith : 1 ≤ W))
  exact hs.trans_le (div_le_div_of_nonneg_left (by linarith : 0 ≤ B-A) hpos (by linarith))

end Wheel210
end Subcubic
