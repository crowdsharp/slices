import Goldbach.IntervalSquare

/-! Construct the actual logarithmic ratios and effective scaled argument
used by the revision-4 Rankin evaluator. -/
namespace Goldbach
namespace RankinSeries
namespace Evaluation
open FixedPoint Logarithm

def log20k : Interval := lnInteger 20000

theorem log20k_sound : Contains (10^15) log20k (Real.log 20000) := by
  simpa only [log20k, Nat.cast_ofNat] using
    lnInteger_sound (by norm_num : 0 < (20000 : ℕ))

theorem reduce20k_eq : reduceRatio 20000 1 = ⟨20000,16384,14⟩ := by
  have hn : Nat.size 20000 = 15 := by
    apply le_antisymm
    · exact Nat.size_le.mpr (by norm_num)
    · have h : 14 < Nat.size 20000 := Nat.lt_size.mpr (by norm_num)
      omega
  have hd : Nat.size 1 = 1 := by simp
  norm_num [reduceRatio, initialReduction, correctReduction, hn, hd]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem log20k_eq : log20k = ⟨9903487552536128,9903487552536129⟩ := by
  unfold log20k lnInteger lnRat lnRatHi
  rw [reduce20k_eq]
  decide

theorem log20k_lo_ge_scale : (10^15 : ℤ) ≤ log20k.lo := by rw [log20k_eq]; norm_num

theorem log20k_lo_pos : 0 < log20k.lo := lt_of_lt_of_le (by norm_num) log20k_lo_ge_scale

def primeRatio (p : ℕ) : Interval := divCode (10^15) (lnInteger p) log20k

theorem primeRatio_sound {p : ℕ} (hp : 0 < p) :
    Contains (10^15) (primeRatio p) (Cutoff.ratio 20000 p) := by
  simpa only [primeRatio, Cutoff.ratio, Nat.cast_ofNat] using
    divCode_sound (by norm_num : (0 : ℤ) < 10^15) (Or.inl log20k_lo_pos)
      (lnInteger_sound hp) log20k_sound

theorem smallPrimeRatio_sound {p : ℕ} (hp : p ∈ Cutoff.primes 20000) :
    Contains (10^15) (primeRatio p) (Cutoff.ratio 20000 p) :=
  primeRatio_sound (ArithmeticSupports.mem_roughPrimes.mp hp).2.2.pos

theorem coefficient_logInputs_sound {k : ℕ} (hk : 0 < k) :
    Contains (10^15) (coefficient (10^15) (Cutoff.primes 20000) primeRatio k)
      (correctionCoefficient (Cutoff.primes 20000) smallWeight (Cutoff.ratio 20000) k) :=
  coefficient_sound (by norm_num)
    (fun _ hp => (ArithmeticSupports.mem_roughPrimes.mp hp).2.2.pos)
    (fun _ hp => smallPrimeRatio_sound hp) hk

def effectiveLog (Q : Interval) : Interval := maximum (lnInterval Q) log20k

theorem effectiveLog_lo_ge_scale (Q : Interval) : (10^15 : ℤ) ≤ (effectiveLog Q).lo :=
  log20k_lo_ge_scale.trans (le_max_right _ _)

theorem effectiveLog_lo_pos (Q : Interval) : 0 < (effectiveLog Q).lo :=
  lt_of_lt_of_le (by norm_num) (effectiveLog_lo_ge_scale Q)

theorem effectiveLog_sound {Q : Interval} {q : ℝ} (hlo : 0 < Q.lo)
    (hq : Contains (10^15) Q q) :
    Contains (10^15) (effectiveLog Q) (Real.log (max q 20000)) := by
  have hq0 := contained_pos (by norm_num : (0 : ℤ) < 10^15) hlo hq
  have hh := maximum_sound (by norm_num : (0 : ℤ) < 10^15) (lnInterval_sound hlo hq) log20k_sound
  change Contains (10^15) (effectiveLog Q) (max (Real.log q) (Real.log 20000)) at hh
  have he : max (Real.log q) (Real.log 20000) = Real.log (max q 20000) := by
    rcases le_total q 20000 with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_le_log hq0 h)]
    · rw [max_eq_left h, max_eq_left (Real.log_le_log (by norm_num) h)]
  rwa [he] at hh

def scaledArgument (A Q : Interval) : Interval :=
  mulCode (10^15) (divCode (10^15) A (effectiveLog Q)) log20k

theorem scaledArgument_sound {A Q : Interval} {α q : ℝ}
    (hA : Contains (10^15) A α) (hlo : 0 < Q.lo) (hq : Contains (10^15) Q q) :
    Contains (10^15) (scaledArgument A Q) ((α/Real.log (max q 20000))*Real.log 20000) :=
  mulCode_sound (by norm_num)
    (divCode_sound (by norm_num) (Or.inl (effectiveLog_lo_pos Q)) hA (effectiveLog_sound hlo hq))
    log20k_sound

/-- Discharge both the small-prime logarithmic ratios and the scaled-argument
containment premises; the separate analytic-error interval remains explicit. -/
theorem upperConstant_logInputs_bound {A Q E : Interval} {α q e : ℝ}
    (hA : Contains (10^15) A α) (hα : 0 ≤ α) (hα4 : α ≤ 4)
    (hlo : 0 < Q.lo) (hq : Contains (10^15) Q q) (hE : Contains (10^15) E e) :
    Revision4.upperConstant α (max q 20000) e ≤
      (upperConstantUnits (10^15) (Cutoff.primes 20000) primeRatio A (scaledArgument A Q) E : ℝ)/(10^15 : ℝ) := by
  have hh := revision4_upperConstant_bound (by norm_num : (0 : ℤ) < 10^15)
    (fun _ hp => smallPrimeRatio_sound hp) hA hα hα4 (le_max_right q 20000)
    (scaledArgument_sound hA hlo hq) hE
  simpa only [Int.cast_pow, Int.cast_ofNat] using hh

end Evaluation
end RankinSeries
end Goldbach
