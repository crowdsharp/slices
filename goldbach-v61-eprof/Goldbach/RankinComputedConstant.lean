import Goldbach.RankinLogInputs

/-! Construct the analytic-error interval and the complete above-20,000
Rankin constant. Prime distribution and prime-array correspondence remain
separate obligations; no numeric output table is assumed correct. -/
open Set
namespace Goldbach
namespace RankinSeries
namespace Evaluation
open FixedPoint Logarithm

theorem input_range_of_assertions {A : Interval} {α : ℝ}
    (hA : Contains (10^15) A α) (hlo : 0 ≤ A.lo) (hhi : A.hi ≤ 4*10^15) :
    0 ≤ α ∧ α ≤ 4 := by
  have hl : (0 : ℝ) ≤ A.lo := by exact_mod_cast hlo
  have hu : (A.hi : ℝ) ≤ 4*(10^15 : ℝ) := by exact_mod_cast hhi
  norm_num [Contains] at hA
  constructor <;> nlinarith [hA.1,hA.2]

theorem exp_input_sound {A : Interval} {α : ℝ}
    (hA : Contains (10^15) A α) (hlo : 0 ≤ A.lo) (hhi : A.hi ≤ 4*10^15) :
    Contains (10^15) (Exponential.intervalEval (10^15) (10^9) logTwo A) (Real.exp α) := by
  have hord := contains_ordered hA
  apply Exponential.revision4_exp_certified hA
  · rw [abs_of_nonneg hlo]
    norm_num at *
    omega
  · rw [abs_of_nonneg (hlo.trans hord)]
    norm_num at *
    omega

def inverseLogSquares (Q : Interval) : Interval :=
  add (divCode (10^15) (exact (10^15) 1) (squareNonneg (10^15) (effectiveLog Q)))
    (divCode (10^15) (exact (10^15) 1) (squareNonneg (10^15) log20k))

theorem inverseLogSquares_sound {Q : Interval} {q : ℝ}
    (hlo : 0 < Q.lo) (hq : Contains (10^15) Q q) :
    Contains (10^15) (inverseLogSquares Q)
      (1/(Real.log (max q 20000))^2+1/(Real.log (20000 : ℝ))^2) := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  have hOne : Contains (10^15) (exact (10^15) 1) (1 : ℝ) := by
    simpa only [Int.cast_one] using exact_sound (10^15) 1
  have heff : 0 < (squareNonneg (10^15) (effectiveLog Q)).lo :=
    hs.trans_le (squareNonneg_lo_ge_scale hs (effectiveLog_lo_ge_scale Q))
  have h20 : 0 < (squareNonneg (10^15) log20k).lo :=
    hs.trans_le (squareNonneg_lo_ge_scale hs log20k_lo_ge_scale)
  exact add_sound
    (divCode_sound hs (Or.inl heff) hOne
      (squareNonneg_sound hs (effectiveLog_lo_pos Q).le (effectiveLog_sound hlo hq)))
    (divCode_sound hs (Or.inl h20) hOne
      (squareNonneg_sound hs log20k_lo_pos.le log20k_sound))

def errorInterval (A Q : Interval) : Interval :=
  mulCode (10^15)
    (mulCode (10^15) (rational (10^15) 1 2)
      (sub (Exponential.intervalEval (10^15) (10^9) logTwo A) (exact (10^15) 1)))
    (inverseLogSquares Q)

theorem errorInterval_sound {A Q : Interval} {α q : ℝ}
    (hA : Contains (10^15) A α) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hQlo : 0 < Q.lo) (hq : Contains (10^15) Q q) :
    Contains (10^15) (errorInterval A Q) (PrimeReciprocalTail.uniformError α (max q 20000)) := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  have hh := mulCode_sound hs
    (mulCode_sound hs (rational_sound (10^15) 1 (by norm_num : (0 : ℤ) < 2))
      (sub_sound (exp_input_sound hA hAlo hAhi) (exact_sound (10^15) 1)))
    (inverseLogSquares_sound hQlo hq)
  simp only [Int.cast_one, Int.cast_ofNat] at hh
  change Contains (10^15) (errorInterval A Q)
    ((1/2 : ℝ)*(Real.exp α-1)*(1/(Real.log (max q 20000))^2+1/(Real.log (20000 : ℝ))^2)) at hh
  convert hh using 1
  rw [PrimeReciprocalTail.uniformError_eq]
  ring

def computedUpperUnits (A Q : Interval) : ℤ :=
  upperConstantUnits (10^15) (Cutoff.primes 20000) primeRatio A
    (scaledArgument A Q) (errorInterval A Q)

/-- No logarithm-ratio, scaled-argument or error-containment premises remain.
Input interval containment and the source's elementary assertions are explicit. -/
theorem computedUpper_bound {A Q : Interval} {α q : ℝ}
    (hA : Contains (10^15) A α) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hQlo : 0 < Q.lo) (hq : Contains (10^15) Q q) :
    Revision4.upperConstant α (max q 20000) (PrimeReciprocalTail.uniformError α (max q 20000)) ≤
      (computedUpperUnits A Q : ℝ)/(10^15 : ℝ) :=
  upperConstant_logInputs_bound hA (input_range_of_assertions hA hAlo hAhi).1
    (input_range_of_assertions hA hAlo hAhi).2 hQlo hq
    (errorInterval_sound hA hAlo hAhi hQlo hq)

theorem computed_log_bound {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {A Q : Interval} {α q z B : ℝ}
    (hA : Contains (10^15) A α) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hQlo : 0 < Q.lo) (hq : Contains (10^15) Q q) (hz : max q 20000 ≤ z)
    (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hRS : ∀ t ∈ Icc 20000 z,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min z 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    LogDP.rankinLog P (α/Real.log z) ≤ (computedUpperUnits A Q : ℝ)/(10^15 : ℝ) :=
  (Revision4.log_bound_of_refined_reciprocal_bounds hprime hP5 hS
    (input_range_of_assertions hA hAlo hAhi).1 (input_range_of_assertions hA hAlo hAhi).2
    (le_max_right q 20000) hz hPz hRS hfinite).trans
      (computedUpper_bound hA hAlo hAhi hQlo hq)

def alphaInput (i : ℕ) : Interval := rational (10^15) ((6+2*i : ℕ) : ℤ) 10

theorem alphaInput_sound (i : ℕ) : Contains (10^15) (alphaInput i) (Revision4.alpha i) := by
  simpa only [alphaInput, Revision4.alpha, Int.cast_natCast, Int.cast_ofNat] using
    rational_sound (10^15) ((6+2*i : ℕ) : ℤ) (by norm_num : (0 : ℤ) < 10)

theorem alphaInput_assertions {i : ℕ} (hi : i < 16) :
    0 ≤ (alphaInput i).lo ∧ (alphaInput i).hi ≤ 4*10^15 := by
  interval_cases i <;> norm_num [alphaInput, rational, ceilDiv]

theorem computedUpper_grid_bound {i : ℕ} (hi : i < 16) {Q : Interval} {q : ℝ}
    (hQlo : 0 < Q.lo) (hq : Contains (10^15) Q q) :
    Revision4.upperConstant (Revision4.alpha i) (max q 20000)
        (PrimeReciprocalTail.uniformError (Revision4.alpha i) (max q 20000)) ≤
      (computedUpperUnits (alphaInput i) Q : ℝ)/(10^15 : ℝ) :=
  computedUpper_bound (alphaInput_sound i) (alphaInput_assertions hi).1
    (alphaInput_assertions hi).2 hQlo hq

end Evaluation
end RankinSeries
end Goldbach
