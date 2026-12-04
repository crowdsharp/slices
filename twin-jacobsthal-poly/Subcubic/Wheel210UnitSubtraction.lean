import Subcubic.Wheel210UnitPrimeBounds
import Subcubic.Wheel210OneLargePrime
import Subcubic.Wheel210Phi

/-! The W/200 split and Phi lower bound for the actual conditioned finite sum.
The unit-factor full-denominator estimates and reciprocal-prime estimate remain
explicit hypotheses until their numerical/analytic imports are discharged. -/
namespace Subcubic
namespace Wheel210
open Oppermann
open scoped BigOperators

noncomputable def unitSplitBudget (W z V : ℝ) : ℝ :=
  unitLogPrimeBudget W z (273/100) V + (329/200)*
    (Real.log 200/Real.log (max z (W/200))+V/(Real.log (max z (W/200)))^3) +
    unitLogWeight W (35/8) z/99999

noncomputable def unitPhiLower (W z V c : ℝ) : ℝ :=
  let L := Real.log z
  let u := Real.log W/L
  let v := max 1 u
  quotientPhi u*L+c-(273/100)*Real.log v - (329/200)*
    (Real.log 200/Real.log (max z (W/200))+V/(Real.log (max z (W/200)))^3) -
    ((v-1)*L+273/100)*V/L^3-((v-1)*L+35/8)/99999

/-- The coefficient 329/200 is charged only when the cofactor is below 200. -/
theorem unit_split_cofactor_upper {W q : ℝ} (hq : 0 < q) (hqW : q ≤ W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100) :
    (35/8)*fullSelbergDenominator (W/q) ≤
      unitLogWeight W (273/100) q + if W/200 < q then 329/200 else 0 := by
  have hW : 0 < W := hq.trans_le hqW
  by_cases hs : W/200 < q
  · rw [if_pos hs]
    have h := hsmall (W/q) ((one_le_div hq).mpr hqW)
    rw [Real.log_div hW.ne' hq.ne'] at h
    unfold unitLogWeight
    linarith
  · rw [if_neg hs, add_zero]
    have h := hlarge (W/q) ((le_div_iff₀ hq).mpr (by linarith))
    rwa [Real.log_div hW.ne' hq.ne'] at h

/-- Splits 1/(q-1) into 1/q and a telescoping correction. -/
theorem unit_split_reciprocal_pointwise {W z : ℝ} (hz : 1 < z) (hzW : z ≤ W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100)
    {q : ℕ} (hq : q ∈ largePrimes W z) :
    (35/8)*(((q : ℝ)-1)⁻¹*fullSelbergDenominator (W/q)) ≤
      (unitLogWeight W (273/100) q + if W/200 < (q : ℝ) then 329/200 else 0)/q +
      unitLogWeight W (35/8) z/((q : ℝ)*(q-1)) := by
  obtain ⟨hp,hqz,hqW⟩ := (mem_largePrimes (by linarith : 0 ≤ W)).mp hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
  have h1 := unit_split_cofactor_upper hq0 hqW hsmall hlarge
  have h2 : (35/8)*fullSelbergDenominator (W/q) ≤ unitLogWeight W (35/8) z := by
    have h := hsmall (W/q) ((one_le_div hq0).mpr hqW)
    rw [Real.log_div (by linarith : W ≠ 0) hq0.ne'] at h
    have := Real.log_le_log (by linarith : 0 < z) hqz
    unfold unitLogWeight
    linarith
  have he : (35/8)*(((q : ℝ)-1)⁻¹*fullSelbergDenominator (W/q)) =
      ((35/8)*fullSelbergDenominator (W/q))/q +
        ((35/8)*fullSelbergDenominator (W/q))/((q : ℝ)*(q-1)) := by
    field_simp [hq0.ne', (show (q : ℝ)-1 ≠ 0 by linarith)]
    <;> ring
  rw [he]
  exact add_le_add (div_le_div_of_nonneg_right h1 hq0.le)
    (div_le_div_of_nonneg_right h2 (mul_nonneg hq0.le (by linarith)))

theorem unit_large_prime_subtraction_upper {W z V : ℝ}
    (hz : 100000 ≤ z) (hzW : z ≤ W) (hV : 0 ≤ V)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100)
    (hprime : ∀ a b : ℝ, z ≤ a → a < b →
      (∑ p ∈ primeWindow a b, 1/(p : ℝ)) ≤
        Real.log (Real.log b)-Real.log (Real.log a)+V/(Real.log a)^3) :
    (35/8)*(∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹*fullSelbergDenominator (W/q)) ≤
      unitSplitBudget W z V := by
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
  have hmain := unit_log_prime_closed hz1 hzW (by norm_num : (0 : ℝ) < 273/100) hV hprime
  have htail := mul_le_mul_of_nonneg_left (split_tail_reciprocal_bound hz1 hzW hprime)
    (by norm_num : (0 : ℝ) ≤ 329/200)
  have hcorr := mul_le_mul_of_nonneg_left (large_prime_reciprocal_correction
    (by linarith : 0 ≤ W) hz).le (unitLogWeight_pos (by linarith : 0 < z) hzW
      (by norm_num : (0 : ℝ) < 35/8)).le
  unfold unitSplitBudget
  calc
    _ ≤ _ := hsum
    _ ≤ _ := add_le_add (add_le_add hmain htail) (by
      simpa only [mul_one_div] using hcorr)

theorem unitPhiLower_eq_subtraction {W z V c : ℝ} (hz : 1 < z) (hzW : z ≤ W) :
    unitPhiLower W z V c = Real.log W+c-unitSplitBudget W z V := by
  have hL := Real.log_pos hz
  have hLW := Real.log_pos (hz.trans_le hzW)
  have hu : 1 ≤ Real.log W/Real.log z :=
    (one_le_div hL).mpr (Real.log_le_log (by linarith : 0 < z) hzW)
  dsimp only [unitPhiLower, unitSplitBudget, unitLogPrimeBudget, unitLogWeight]
  rw [max_eq_right hu, quotientPhi_eq_upper hu,
    Real.log_div hLW.ne' hL.ne']
  ring_nf
  field_simp [hL.ne']
  <;> ring

/-- The large-W branch is the exact Phi formula applied to the finite J sum. -/
theorem conditioned_unitPhi_lower_of_le {W z V c : ℝ}
    (hz : 100000 ≤ z) (hzW : z ≤ W) (hWz : W < z^2) (hV : 0 ≤ V)
    (hlower : Real.log W+c ≤ (35/8)*fullSelbergDenominator W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100)
    (hprime : ∀ a b : ℝ, z ≤ a → a < b →
      (∑ p ∈ primeWindow a b, 1/(p : ℝ)) ≤
        Real.log (Real.log b)-Real.log (Real.log a)+V/(Real.log a)^3) :
    unitPhiLower W z V c ≤ (35/8)*selbergDenominator W z := by
  rw [unitPhiLower_eq_subtraction (by linarith : 1 < z) hzW,
    selbergDenominator_one_large_prime (by linarith : 0 ≤ W) (by linarith : 7 < z) hWz]
  have := unit_large_prime_subtraction_upper hz hzW hV hsmall hlarge hprime
  linarith

theorem unitPhiLower_le_full_of_lt {W z V c : ℝ}
    (hW : 1 < W) (hz : 1 < z) (hWz : W < z) (hV : 0 ≤ V) :
    unitPhiLower W z V c ≤ Real.log W+c := by
  have hL := Real.log_pos hz
  have hu : Real.log W/Real.log z ≤ 1 :=
    (div_le_one hL).mpr (Real.log_le_log (by linarith : 0 < W) hWz.le)
  have ha : 1 < max z (W/200) := hz.trans_le (le_max_left _ _)
  have hLa := Real.log_pos ha
  have h200 : 0 ≤ Real.log (200 : ℝ) := Real.log_nonneg (by norm_num)
  have htail : 0 ≤ (329/200 : ℝ)*(Real.log 200/Real.log (max z (W/200))+
      V/(Real.log (max z (W/200)))^3) := by positivity
  have herr : 0 ≤ (273/100 : ℝ)*V/(Real.log z)^3 := by positivity
  dsimp only [unitPhiLower]
  rw [max_eq_left hu, quotientPhi_eq_self hu, Real.log_one]
  have he : Real.log W/Real.log z*Real.log z = Real.log W :=
    div_mul_cancel₀ _ hL.ne'
  simp only [sub_self, zero_mul, zero_add, mul_zero, sub_zero, he]
  linarith

/-- Complete conditioned Phi assembly, including W<z and W=z.
The stronger full-J and prime estimates are hypotheses, not established here. -/
theorem conditioned_unitPhi_lower {W z V c : ℝ}
    (hW : 15 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2) (hV : 0 ≤ V)
    (hlower : Real.log W+c ≤ (35/8)*fullSelbergDenominator W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100)
    (hprime : ∀ a b : ℝ, z ≤ a → a < b →
      (∑ p ∈ primeWindow a b, 1/(p : ℝ)) ≤
        Real.log (Real.log b)-Real.log (Real.log a)+V/(Real.log a)^3) :
    unitPhiLower W z V c ≤ (35/8)*selbergDenominator W z := by
  by_cases h : W < z
  · rw [selbergDenominator_eq_full_of_lt (by linarith : 0 ≤ W) h]
    exact (unitPhiLower_le_full_of_lt (by linarith) (by linarith) h hV).trans hlower
  · exact conditioned_unitPhi_lower_of_le hz (le_of_not_gt h) hWz hV hlower hsmall hlarge hprime

/-- The same cumulative prime hypothesis feeds both Phi and Pass89's TV Abel bound. -/
theorem conditioned_unitPhi_lower_of_prefix {W z V c C : ℝ}
    (hW : 15 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2) (hV : 0 ≤ V)
    (hlower : Real.log W+c ≤ (35/8)*fullSelbergDenominator W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100)
    (hprefix : ∀ t : ℝ, z ≤ t →
      |VariationAbel.primeReciprocalPrefix t - Real.log (Real.log t) - C| ≤
        V / (2 * (Real.log t)^3)) :
    unitPhiLower W z V c ≤ (35/8)*selbergDenominator W z := by
  exact conditioned_unitPhi_lower hW hz hWz hV hlower hsmall hlarge
    (fun _ _ hza hab => reciprocal_interval_of_prefix (by linarith) hV hprefix hza hab)

end Wheel210
end Subcubic
