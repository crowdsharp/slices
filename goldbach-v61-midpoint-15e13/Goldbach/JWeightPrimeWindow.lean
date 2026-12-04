import Goldbach.JWeightLogEnvelope

/-! Full prime-window masses and a two-sided discrepancy bound. The finite
window is unconditional; logarithmic discrepancies require explicit endpoint
envelopes for the actual reciprocal-prime sum. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian

def primeJWindow (z U : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈z⌉₊ ⌊U⌋₊).filter Nat.Prime

theorem mem_primeJWindow {z U : ℝ} (hU : 0 ≤ U) {p : ℕ} :
    p ∈ primeJWindow z U ↔ p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) ≤ U := by
  simp only [primeJWindow, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hU]
  tauto

theorem primeJWindow_subset_of_support {B : Finset ℕ} {z U : ℝ}
    (hU : 0 ≤ U) (hp : ∀ p ∈ B, p.Prime)
    (hlow : ∀ p ∈ B, z ≤ (p : ℝ)) (hhigh : ∀ p ∈ B, (p : ℝ) ≤ U) :
    B ⊆ primeJWindow z U := fun p h => (mem_primeJWindow hU).mpr ⟨hp p h,hlow p h,hhigh p h⟩

/-- Exact finite window certification also certifies every smaller prime support. -/
theorem firstMass_le_primeJWindow {B : Finset ℕ} {z U : ℝ}
    (hz : 3 ≤ z) (hU : 0 ≤ U) (hp : ∀ p ∈ B, p.Prime)
    (hlow : ∀ p ∈ B, z ≤ (p : ℝ)) (hhigh : ∀ p ∈ B, (p : ℝ) ≤ U) :
    firstMass B LogDP.jWeight ≤ firstMass (primeJWindow z U) LogDP.jWeight := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (primeJWindow_subset_of_support hU hp hlow hhigh)
  intro p hp _
  apply LogDP.jWeight_nonneg
  exact_mod_cast hz.trans ((mem_primeJWindow hU).mp hp).2.1

/-- The analytic prime window is exactly the missing support of a rough-prime seed. -/
theorem missingPrimes_rough_eq_window {z : ℕ} (hz : 5 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    missingPrimes (roughPrimes z) W = primeJWindow z W := by
  ext p
  rw [mem_missing_roughPrimes hW, mem_primeJWindow hW]
  constructor
  · rintro ⟨hp,hp5,hpz,hpW⟩
    exact ⟨hp,by exact_mod_cast hpz,hpW⟩
  · rintro ⟨hp,hpz,hpW⟩
    have hpzn : z ≤ p := by exact_mod_cast hpz
    exact ⟨hp,hz.trans hpzn,hpzn,hpW⟩

/-- One certified finite upper window covers every smaller denominator level. -/
theorem firstMass_missing_rough_le_window {z : ℕ} (hz : 5 ≤ z) {W U : ℝ}
    (hW : 0 ≤ W) (hWU : W ≤ U) :
    firstMass (missingPrimes (roughPrimes z) W) LogDP.jWeight ≤
      firstMass (primeJWindow z U) LogDP.jWeight := by
  apply firstMass_le_primeJWindow (by exact_mod_cast (show 3 ≤ z by omega)) (hW.trans hWU)
  · intro p hp
    exact ((mem_missing_roughPrimes hW).mp hp).1
  · intro p hp
    exact_mod_cast ((mem_missing_roughPrimes hW).mp hp).2.2.1
  · intro p hp
    exact (((mem_missing_roughPrimes hW).mp hp).2.2.2).trans hWU

/-- Excluding the lower endpoint only decreases the full nonnegative prime mass. -/
theorem primeJWindow_firstMass_ge_difference {z U : ℝ} (hz : 3 ≤ z) (hzU : z ≤ U) :
    2*(PrimeReciprocalTail.harmonic U - PrimeReciprocalTail.harmonic z) ≤
      firstMass (primeJWindow z U) LogDP.jWeight := by
  have hz0 : 0 ≤ z := by linarith
  have hU0 := hz0.trans hzU
  have hrec : primeReciprocalWindow z U ≤ ∑ p ∈ primeJWindow z U, 1/(p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
      exact (mem_primeJWindow hU0).mpr ⟨hprime,((Nat.floor_lt hz0).mp hl).le,
        (Nat.le_floor_iff hU0).mp hu⟩
    · intro p _ _
      exact div_nonneg (by norm_num) (Nat.cast_nonneg p)
  rw [primeReciprocalWindow_eq_difference hzU] at hrec
  have hs : 0 ≤ ∑ p ∈ primeJWindow z U, jWeightShift p := by
    apply Finset.sum_nonneg
    intro p hp
    apply jWeightShift_nonneg
    exact_mod_cast hz.trans ((mem_primeJWindow hU0).mp hp).2.1
  rw [firstMass_eq_reciprocal_add_shift]
  linarith

/-- A two-sided interval discrepancy, suitable for a later weighted comparison. -/
theorem primeJWindow_log_discrepancy {z U C : ℝ} (hz : 3 < z) (hzU : z ≤ U)
    (hzerr : |PrimeReciprocalTail.harmonic z-(Real.log (Real.log z)+C)| ≤ PrimeReciprocalTail.delta z)
    (hUerr : |PrimeReciprocalTail.harmonic U-(Real.log (Real.log U)+C)| ≤ PrimeReciprocalTail.delta U) :
    |firstMass (primeJWindow z U) LogDP.jWeight - 2*Real.log (Real.log U/Real.log z)| ≤ jWeightLogError z := by
  have hU0 : 0 ≤ U := by linarith
  have hvalid := fun p (hp : p ∈ primeJWindow z U) => (mem_primeJWindow hU0).mp hp
  have hupper := firstMass_le_log_of_endpoint_abs hz hzU
    (fun p hp => (hvalid p hp).1) (fun p hp => (hvalid p hp).2.1) (fun p hp => (hvalid p hp).2.2) hzerr hUerr
  have hlower := primeJWindow_firstMass_ge_difference (le_of_lt hz) hzU
  have hzupper := (abs_le.mp hzerr).2
  have hUlower := (abs_le.mp hUerr).1
  have herr := delta_pair_error_le (by linarith : 1 < z) hzU
  have hlog : Real.log (Real.log U/Real.log z) = Real.log (Real.log U)-Real.log (Real.log z) :=
    Real.log_div (ne_of_gt (Real.log_pos (by linarith))) (ne_of_gt (Real.log_pos (by linarith)))
  have htail : 0 ≤ 4/(z-3) := div_nonneg (by norm_num) (by linarith)
  unfold jWeightLogEnvelope at hupper
  apply abs_le.mpr
  constructor
  · rw [hlog]
    unfold jWeightLogError
    linarith
  · linarith

theorem primeJWindow_power_discrepancy {z u C : ℝ} (hz : 3 < z) (hu : 1 ≤ u)
    (hzerr : |PrimeReciprocalTail.harmonic z-(Real.log (Real.log z)+C)| ≤ PrimeReciprocalTail.delta z)
    (hUerr : |PrimeReciprocalTail.harmonic (z^u)-(Real.log (Real.log (z^u))+C)| ≤ PrimeReciprocalTail.delta (z^u)) :
    |firstMass (primeJWindow z (z^u)) LogDP.jWeight - 2*Real.log u| ≤ jWeightLogError z := by
  have hzu : z ≤ z^u := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ z by linarith) hu
  have h := primeJWindow_log_discrepancy hz hzu hzerr hUerr
  have hlog : Real.log (Real.log (z^u)/Real.log z) = Real.log u := by
    rw [Real.log_rpow (by linarith : 0 < z) u, mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by linarith)))]
  simpa only [hlog] using h

end ArithmeticSupports
end Goldbach
