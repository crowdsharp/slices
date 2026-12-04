import Subcubic.RankinPrefixAssembly
import Subcubic.RankinPrefixBoard
import Subcubic.RankinEndpointBound

/-! Kernel-certified finite prefix and explicit V=5 Rankin remainder bounds. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem rankinPrimePrefix_le_certified :
    rankinPrimePrefix ≤ (65528347 : ℝ)/10000000 := by
  rw [rankinPrimePrefix_eq_odd_block]
  exact RankinPrefixFinite.prefix_mass_bound

theorem rankinPrimePrefix_lt_6553 : rankinPrimePrefix < (6553 : ℝ)/1000 :=
  rankinPrimePrefix_le_certified.trans_lt (by norm_num)

noncomputable def rankinExplicitLogBound (C s u : ℝ) : ℝ :=
  -s/5*u + C + (∫ v in (Real.log 100000)..u, Real.exp (v/5)/v) +
    5*Real.exp (u/5)/(Real.log 100000)^3

theorem rankinLogBound_le_explicit {C : ℝ} (hC : rankinPrimePrefix ≤ C)
    (s u : ℝ) : rankinLogBound s u ≤ rankinExplicitLogBound C s u := by
  unfold rankinLogBound rankinExplicitLogBound
  linarith

theorem oddBoard_rankin_remainder_explicit_endpoints (hprime : ReciprocalPrimeInput)
    (m K : ℕ) {C z₀ z z₁ s : ℝ} (hC : rankinPrimePrefix ≤ C)
    (hz₀ : 100000 ≤ z₀) (hlo : z₀ ≤ z) (hhi : z ≤ z₁) (hs : 0 < s) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|) <
      z^s*Real.exp (max (rankinExplicitLogBound C s (Real.log z₀))
        (rankinExplicitLogBound C s (Real.log z₁))) := by
  apply (oddBoard_rankin_remainder_endpoints hprime m K hz₀ hlo hhi hs).trans_le
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith : 0 ≤ z) _)
  exact Real.exp_le_exp.mpr (max_le_max
    (rankinLogBound_le_explicit hC s _) (rankinLogBound_le_explicit hC s _))

theorem oddBoard_rankin_remainder_certified_endpoints (hprime : ReciprocalPrimeInput)
    (m K : ℕ) {z₀ z z₁ s : ℝ} (hz₀ : 100000 ≤ z₀)
    (hlo : z₀ ≤ z) (hhi : z ≤ z₁) (hs : 0 < s) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|) <
      z^s*Real.exp (max (rankinExplicitLogBound (65528347/10000000) s (Real.log z₀))
        (rankinExplicitLogBound (65528347/10000000) s (Real.log z₁))) :=
  oddBoard_rankin_remainder_explicit_endpoints hprime m K
    rankinPrimePrefix_le_certified hz₀ hlo hhi hs

theorem oddBoard_rankin_remainder_6553_endpoints (hprime : ReciprocalPrimeInput)
    (m K : ℕ) {z₀ z z₁ s : ℝ} (hz₀ : 100000 ≤ z₀)
    (hlo : z₀ ≤ z) (hhi : z ≤ z₁) (hs : 0 < s) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|) <
      z^s*Real.exp (max (rankinExplicitLogBound (6553/1000) s (Real.log z₀))
        (rankinExplicitLogBound (6553/1000) s (Real.log z₁))) :=
  oddBoard_rankin_remainder_explicit_endpoints hprime m K
    rankinPrimePrefix_lt_6553.le hz₀ hlo hhi hs

theorem oddBoard_rankin_remainder_certified_ratio (hprime : ReciprocalPrimeInput)
    (m K : ℕ) {z₀ z z₁ s : ℝ} (hz₀ : 100000 ≤ z₀)
    (hlo : z₀ ≤ z) (hhi : z ≤ z₁) (hs : 0 < s) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|)/(z^s) <
      Real.exp (max (rankinExplicitLogBound (65528347/10000000) s (Real.log z₀))
        (rankinExplicitLogBound (65528347/10000000) s (Real.log z₁))) := by
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < z) s)).mpr
  simpa only [mul_comm] using
    oddBoard_rankin_remainder_certified_endpoints hprime m K hz₀ hlo hhi hs

theorem oddBoard_rankin_remainder_certified_pointwise (hprime : ReciprocalPrimeInput)
    (m K : ℕ) {z s : ℝ} (hz : 100000 ≤ z) (hs : 0 < s) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|) <
      z^s*Real.exp (rankinExplicitLogBound (65528347/10000000) s (Real.log z)) := by
  simpa only [max_self] using oddBoard_rankin_remainder_certified_endpoints
    hprime m K hz (le_refl z) (le_refl z) hs

end Subcubic
