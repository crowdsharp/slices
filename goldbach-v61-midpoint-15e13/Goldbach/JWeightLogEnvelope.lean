import Goldbach.JWeightFirstMoment

/-! The manuscript-shaped first-moment envelope, derived from explicit bounds
on the actual cumulative reciprocal-prime sum at the two endpoints. The prime
endpoint bounds themselves remain hypotheses, not declarations of facts. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian

/-- Separate lower and upper endpoint errors are enough for an unweighted moment. -/
theorem firstMass_le_endpoint_bounds {B : Finset ℕ} {z U C ea eb : ℝ}
    (hz : 3 < z) (hzU : z ≤ U) (hprime : ∀ p ∈ B, p.Prime)
    (hlow : ∀ p ∈ B, z ≤ (p : ℝ)) (hhigh : ∀ p ∈ B, (p : ℝ) ≤ U)
    (hlo : Real.log (Real.log z)+C-ea ≤ PrimeReciprocalTail.harmonic z)
    (hhi : PrimeReciprocalTail.harmonic U ≤ Real.log (Real.log U)+C+eb) :
    firstMass B LogDP.jWeight ≤
      2*Real.log (Real.log U/Real.log z) + 2*(ea+eb) + 4/(z-3) := by
  have hm := firstMass_le_harmonic_difference hz hzU hprime hlow hhigh
  have hz1 : 1 < z := by linarith
  have hU1 : 1 < U := hz1.trans_le hzU
  rw [Real.log_div (ne_of_gt (Real.log_pos hU1)) (ne_of_gt (Real.log_pos hz1))]
  linarith

def jWeightLogError (z : ℝ) : ℝ := 2/(Real.log z)^2 + 4/(z-3)

def jWeightLogEnvelope (z U : ℝ) : ℝ :=
  2*Real.log (Real.log U/Real.log z) + jWeightLogError z

theorem jWeightLogError_nonneg {z : ℝ} (hz : 3 < z) : 0 ≤ jWeightLogError z := by
  unfold jWeightLogError
  exact add_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
    (div_nonneg (by norm_num) (by linarith))

theorem jWeightLogEnvelope_nonneg {z U : ℝ} (hz : 3 < z) (hzU : z ≤ U) :
    0 ≤ jWeightLogEnvelope z U := by
  have hz1 : 1 < z := by linarith
  have hlog : 0 < Real.log z := Real.log_pos hz1
  have hratio : 1 ≤ Real.log U / Real.log z :=
    (one_le_div hlog).mpr (Real.log_le_log (by linarith) hzU)
  exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hratio)) (jWeightLogError_nonneg hz)

theorem jWeightLogEnvelope_mono_upper {z U V : ℝ} (hz : 3 < z) (hzU : z ≤ U) (hUV : U ≤ V) :
    jWeightLogEnvelope z U ≤ jWeightLogEnvelope z V := by
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hz1 : 1 < z := by linarith
  apply Real.log_le_log (div_pos (Real.log_pos (hz1.trans_le hzU)) (Real.log_pos hz1))
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hUV) (Real.log_pos hz1).le

theorem delta_pair_error_le {z U : ℝ} (hz : 1 < z) (hzU : z ≤ U) :
    2*(PrimeReciprocalTail.delta z + PrimeReciprocalTail.delta U) ≤ 2/(Real.log z)^2 := by
  have h := PrimeReciprocalTail.delta_antitone hz hzU
  have he : 4*PrimeReciprocalTail.delta z = 2/(Real.log z)^2 := by
    unfold PrimeReciprocalTail.delta
    ring
  linarith

/-- Exactly the 2/log(z)^2 + 4/(z-3) error, including an inclusive lower prime. -/
theorem firstMass_le_log_envelope {B : Finset ℕ} {z U C : ℝ}
    (hz : 3 < z) (hzU : z ≤ U) (hprime : ∀ p ∈ B, p.Prime)
    (hlow : ∀ p ∈ B, z ≤ (p : ℝ)) (hhigh : ∀ p ∈ B, (p : ℝ) ≤ U)
    (hlo : Real.log (Real.log z)+C-PrimeReciprocalTail.delta z ≤ PrimeReciprocalTail.harmonic z)
    (hhi : PrimeReciprocalTail.harmonic U ≤ Real.log (Real.log U)+C+PrimeReciprocalTail.delta U) :
    firstMass B LogDP.jWeight ≤ jWeightLogEnvelope z U := by
  have h := firstMass_le_endpoint_bounds hz hzU hprime hlow hhigh hlo hhi
  have he := delta_pair_error_le (by linarith : 1 < z) hzU
  unfold jWeightLogEnvelope jWeightLogError
  linarith

theorem firstMass_le_log_of_endpoint_abs {B : Finset ℕ} {z U C : ℝ}
    (hz : 3 < z) (hzU : z ≤ U) (hprime : ∀ p ∈ B, p.Prime)
    (hlow : ∀ p ∈ B, z ≤ (p : ℝ)) (hhigh : ∀ p ∈ B, (p : ℝ) ≤ U)
    (hzerr : |PrimeReciprocalTail.harmonic z-(Real.log (Real.log z)+C)| ≤ PrimeReciprocalTail.delta z)
    (hUerr : |PrimeReciprocalTail.harmonic U-(Real.log (Real.log U)+C)| ≤ PrimeReciprocalTail.delta U) :
    firstMass B LogDP.jWeight ≤ jWeightLogEnvelope z U := by
  apply firstMass_le_log_envelope hz hzU hprime hlow hhigh
  · have h := (abs_le.mp hzerr).1; linarith
  · have h := (abs_le.mp hUerr).2; linarith

/-- At U=z^u the logarithmic ratio is exactly u. -/
theorem jWeightLogEnvelope_power {z : ℝ} (hz : 1 < z) (u : ℝ) :
    jWeightLogEnvelope z (z^u) = 2*Real.log u + jWeightLogError z := by
  unfold jWeightLogEnvelope
  rw [Real.log_rpow (by linarith : 0 < z) u]
  rw [mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos hz))]

theorem firstMass_le_power_envelope {B : Finset ℕ} {z u C : ℝ}
    (hz : 3 < z) (hu : 1 ≤ u) (hprime : ∀ p ∈ B, p.Prime)
    (hlow : ∀ p ∈ B, z ≤ (p : ℝ)) (hhigh : ∀ p ∈ B, (p : ℝ) ≤ z^u)
    (hlo : Real.log (Real.log z)+C-PrimeReciprocalTail.delta z ≤ PrimeReciprocalTail.harmonic z)
    (hhi : PrimeReciprocalTail.harmonic (z^u) ≤
      Real.log (Real.log (z^u))+C+PrimeReciprocalTail.delta (z^u)) :
    firstMass B LogDP.jWeight ≤ 2*Real.log u + jWeightLogError z := by
  have hzu : z ≤ z^u := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ z by linarith) hu
  have h := firstMass_le_log_envelope hz hzu hprime hlow hhigh hlo hhi
  simpa only [jWeightLogEnvelope_power (show 1 < z by linarith)] using h

/-- Degenerate intervals have no support and require no analytic input. -/
theorem firstMass_eq_zero_of_high_lt_low {B : Finset ℕ} {z U : ℝ}
    (hUz : U < z) (hlow : ∀ p ∈ B, z ≤ (p : ℝ)) (hhigh : ∀ p ∈ B, (p : ℝ) ≤ U) :
    firstMass B LogDP.jWeight = 0 := by
  have hB : B = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
    intro p hp
    exact (not_le_of_gt hUz) ((hlow p hp).trans (hhigh p hp)))
  simp [hB, firstMass]

/-- Supplies the exact first-moment premise of the finite fourth-order lower bound. -/
theorem j0CartesianFourLower_log_le {P : Finset ℕ} {W z C : ℝ}
    (hz : 4 ≤ z) (hzW : z ≤ W) (hBz : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ))
    (hcut : W < z^5)
    (hlo : Real.log (Real.log z)+C-PrimeReciprocalTail.delta z ≤ PrimeReciprocalTail.harmonic z)
    (hhi : PrimeReciprocalTail.harmonic W ≤ Real.log (Real.log W)+C+PrimeReciprocalTail.delta W) :
    j0CartesianFourLower P W z (jWeightLogEnvelope z W) ≤ higherJ0Sum P W := by
  have hW : 0 ≤ W := by linarith
  apply j0CartesianFourLower_le hW hz hBz hcut
  exact firstMass_le_log_envelope (by linarith) hzW
    (fun p hp => (missingPrimes_valid P W p hp).1) hBz
    (fun p hp => ((mem_missingPrimes hW).mp hp).2.2.1) hlo hhi

theorem normalizedJ_cartesianFour_log_lower {P : Finset ℕ} {W C : ℝ} {z : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hz : 8 ≤ z) (hzW : (z : ℝ) ≤ W)
    (hBz : ∀ p ∈ missingPrimes P W, z ≤ p) (hcut : W < (z : ℝ)^5)
    (hlo : Real.log (Real.log z)+C-PrimeReciprocalTail.delta z ≤ PrimeReciprocalTail.harmonic z)
    (hhi : PrimeReciprocalTail.harmonic W ≤ Real.log (Real.log W)+C+PrimeReciprocalTail.delta W) :
    LogDP.sieveDensity P * j0CartesianFourLower P W z (jWeightLogEnvelope z W) - 4/((z : ℝ)-7) ≤
      LogDP.normalizedJ P W := by
  have hz8 : (8 : ℝ) ≤ z := by exact_mod_cast hz
  have hW : 0 ≤ W := by linarith
  apply normalizedJ_cartesianFour_lower hP hW hz hBz hcut
  exact firstMass_le_log_envelope (by linarith) hzW
    (fun p hp => (missingPrimes_valid P W p hp).1)
    (fun p hp => by exact_mod_cast hBz p hp)
    (fun p hp => ((mem_missingPrimes hW).mp hp).2.2.1) hlo hhi

end ArithmeticSupports
end Goldbach
