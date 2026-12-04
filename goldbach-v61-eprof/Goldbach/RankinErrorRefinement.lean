import Goldbach.RankinStieltjes

/-! A one-sided finite-range reciprocal-prime bound sharpens the global
Stieltjes estimate enough to recover revision 4's smaller uniform error.
Both prime-distribution bounds remain explicit assumptions. -/
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace PrimeReciprocalTail

/-- Positivity of the cumulative discrepancy up to T removes the lower
endpoint error. The global envelope beyond T then costs only delta(T). -/
theorem moment_le_half_error {a T b B σ : ℝ} (ha : 1 < a) (haT : a ≤ T)
    (hab : a ≤ b) (hσ : 0 ≤ σ) (hthree : 3*delta T ≤ delta a)
    (hRS : ∀ t ∈ Icc a b, |harmonic t-(Real.log (Real.log t)+B)| ≤ delta t)
    (hfinite : ∀ t ∈ Icc a (min b T), Real.log (Real.log t)+B ≤ harmonic t) :
    moment a b σ ≤ (∫ t in a..b, (t^σ-1)/(t*Real.log t))+
      (b^σ-1)*(delta a+delta b)/2 := by
  have hfb : 0 ≤ b^σ-1 := sub_nonneg.mpr (Real.one_le_rpow (ha.le.trans hab) hσ)
  have hu : harmonic b ≤ Real.log (Real.log b)+B+delta b := by
    have hh := (abs_le.mp (hRS b ⟨hab,le_rfl⟩)).2
    linarith
  by_cases hbT : b ≤ T
  · have hl : ∀ t ∈ Icc a b, Real.log (Real.log t)+B-(0 : ℝ) ≤ harmonic t := by
      intro t ht
      simpa only [sub_zero] using hfinite t (by simpa only [min_eq_left hbT] using ht)
    have hm := moment_le_of_uniform_error ha hab hσ hl hu
    have hd := delta_antitone ha hab
    have hmulf := mul_le_mul_of_nonneg_left hd hfb
    simp only [zero_add] at hm
    linarith
  · have hTb : T ≤ b := le_of_not_ge hbT
    have hl : ∀ t ∈ Icc a b, Real.log (Real.log t)+B-delta T ≤ harmonic t := by
      intro t ht
      by_cases htT : t ≤ T
      · have hh := hfinite t ⟨ht.1,le_min ht.2 htT⟩
        linarith [delta_nonneg T]
      · have hh := (abs_le.mp (hRS t ht)).1
        have hd := delta_antitone (ha.trans_le haT) (le_of_not_ge htT)
        linarith
    have hm := moment_le_of_uniform_error ha hab hσ hl hu
    have hd := delta_antitone (ha.trans_le haT) hTb
    have hcoef : delta T+delta b ≤ (delta a+delta b)/2 := by linarith
    have hmulf := mul_le_mul_of_nonneg_left hcoef hfb
    linarith

/-- An exact logarithmic comparison, using 20000<=2^15 and 2^26<=10^8.
The integers 3*15^2=675<676=26^2 certify the needed error ratio. -/
theorem cutoff_error_ratio : 3*delta 100000000 ≤ delta 20000 := by
  have htwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have ha : 0 < Real.log (20000 : ℝ) := Real.log_pos (by norm_num)
  have hT : 0 < Real.log (100000000 : ℝ) := Real.log_pos (by norm_num)
  have hlow := Real.log_le_log (by norm_num : (0 : ℝ) < 20000)
    (by norm_num : (20000 : ℝ) ≤ 2^15)
  rw [Real.log_pow] at hlow
  have hhigh := Real.log_le_log (by positivity : (0 : ℝ) < 2^26)
    (by norm_num : (2 : ℝ)^26 ≤ 100000000)
  rw [Real.log_pow] at hhigh
  norm_num only [Nat.cast_ofNat] at hlow hhigh
  have hlow2 := mul_self_le_mul_self ha.le hlow
  have hhigh2 := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 26*Real.log 2) hhigh
  unfold delta
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (Real.log (2 : ℝ))]

/-- At the normalized Rankin exponent the refined moment error is half
of the error produced from the two-sided global envelope alone. -/
theorem scaled_moment_le_half_error {z α B : ℝ} (hz : 20000 ≤ z) (hα : 0 ≤ α)
    (hRS : ∀ t ∈ Icc 20000 z, |harmonic t-(Real.log (Real.log t)+B)| ≤ delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min z 100000000),
      Real.log (Real.log t)+B ≤ harmonic t) :
    moment 20000 z (α/Real.log z) ≤
      (∫ t in (20000 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+
      (Real.exp α-1)*(delta 20000+delta z)/2 := by
  have hz1 : 1 < z := by linarith
  have hl := Real.log_pos hz1
  have hp : z^(α/Real.log z) = Real.exp α := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < z)]
    congr 1
    field_simp
  simpa only [hp] using moment_le_half_error (by norm_num : (1 : ℝ) < 20000)
    (by norm_num : (20000 : ℝ) ≤ 100000000) hz (div_nonneg hα hl.le)
    cutoff_error_ratio hRS hfinite

/-- The smaller final log error displayed by precompute_rr_above. -/
def uniformError (α zeff : ℝ) : ℝ :=
  (Real.exp α-1)*(delta 20000+delta zeff)

theorem uniformError_eq (α zeff : ℝ) :
    uniformError α zeff = (Real.exp α-1)/2*
      (1/(Real.log zeff)^2+1/(Real.log (20000 : ℝ))^2) := by
  unfold uniformError delta
  simp only [one_div, mul_inv_rev]
  ring

theorem tail_moment_le_refined {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    {α zeff z B : ℝ} (hα : 0 ≤ α) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hRS : ∀ t ∈ Icc 20000 z, |harmonic t-(Real.log (Real.log t)+B)| ≤ delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min z 100000000),
      Real.log (Real.log t)+B ≤ harmonic t) :
    (∑ p ∈ P \ RankinSeries.Cutoff.primes 20000,
      ((p : ℝ)^(α/Real.log z)-1)/(p : ℝ)) ≤
      (∫ t in (20000 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+
      uniformError α zeff/2 := by
  have hz1 : 1 < z := by linarith
  have hs := support_moment_le (P := P \ RankinSeries.Cutoff.primes 20000)
    (by norm_num : (0 : ℝ) ≤ 20000) (heff.trans hz)
    (div_nonneg hα (Real.log_pos hz1).le)
    (fun p hp => hprime p (Finset.mem_sdiff.mp hp).1)
    (fun p hp => by exact_mod_cast tail_prime_gt_20k hprime hP5 hp)
    (fun p hp => (hPz p (Finset.mem_sdiff.mp hp).1).le)
  have hm := scaled_moment_le_half_error (heff.trans hz) hα hRS hfinite
  have he := div_le_div_of_nonneg_right (moment_error_mono hα (by linarith) hz)
    (by norm_num : (0 : ℝ) ≤ 2)
  exact hs.trans (hm.trans (add_le_add_left he _))

end PrimeReciprocalTail

namespace RankinSeries
namespace Revision4

/-- The smaller uniform error is justified from the global envelope PLUS
the one-sided finite-range lower bound, with the same constant B in both. -/
theorem log_bound_of_refined_reciprocal_bounds {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {α zeff z B : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hRS : ∀ t ∈ Icc 20000 z,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min z 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    LogDP.rankinLog P (α/Real.log z) ≤
      upperConstant α zeff (PrimeReciprocalTail.uniformError α zeff) := by
  have hm := PrimeReciprocalTail.tail_moment_le_refined hprime hP5 hα heff hz hPz hRS hfinite
  have hl := log_bound_of_prime_moment
    (fun p hp => le_trans (by norm_num) (hP5 p hp)) hS hα hα4 heff hz hm
  have he : 2*(PrimeReciprocalTail.uniformError α zeff/2) =
      PrimeReciprocalTail.uniformError α zeff := by ring
  rwa [he] at hl

theorem candidate_of_refined_reciprocal_bounds {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {α zeff z u W B : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hPz : ∀ p ∈ P, (p : ℝ) < z) (hW : z^u ≤ W)
    (hRS : ∀ t ∈ Icc 20000 z,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min z 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    1-Real.exp (upperConstant α zeff (PrimeReciprocalTail.uniformError α zeff)-α*u) ≤
      LogDP.normalizedJ P W :=
  LogDP.rankin_kernel_candidate (fun p hp => le_trans (by norm_num) (hP5 p hp))
    (by linarith) hα hW
    (log_bound_of_refined_reciprocal_bounds hprime hP5 hS hα hα4 heff hz hPz hRS hfinite)

theorem rounded_inverse_of_refined_reciprocal_bounds {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {α zeff z u W B T : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hPz : ∀ p ∈ P, (p : ℝ) < z) (hW : z^u ≤ W)
    (hRS : ∀ t ∈ Icc 20000 z,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min z 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t)
    (hT : upperConstant α zeff (PrimeReciprocalTail.uniformError α zeff)-α*u ≤ T)
    {s H : ℤ} (hs : 0 < s) (hH : Real.exp T ≤ (H : ℝ)/(s : ℝ)) (hmargin : H < s) :
    0 < LogDP.normalizedJ P W ∧
      1/LogDP.normalizedJ P W ≤ (s : ℝ)/((s-H : ℤ) : ℝ) :=
  LogDP.rounded_rankin_inverse (fun p hp => le_trans (by norm_num) (hP5 p hp))
    (by linarith) hα hW
    (log_bound_of_refined_reciprocal_bounds hprime hP5 hS hα hα4 heff hz hPz hRS hfinite)
    hT hs hH hmargin

end Revision4
end RankinSeries
end Goldbach
