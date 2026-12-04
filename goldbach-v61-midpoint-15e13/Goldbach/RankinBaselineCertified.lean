import Goldbach.RankinFloor

/-! The initialized and clamped Rankin contribution with its one-unit
baseline proved, either by the elementary cutoff bound or a positive grid
candidate. The separate inclusion-exclusion update is not included. -/
open Set
namespace Goldbach
namespace RankinSeries
namespace RoundedBranch
open FixedPoint Evaluation

theorem clamped_precomputed_bound {P : Finset ℕ} {Q U : Interval} {qmin q u W B : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hS : 20000 ≤ q → Cutoff.primes 20000 ⊆ P)
    (hQlo : 0 < Q.lo) (hQ : Contains (10^15) Q qmin)
    (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hW : q^u ≤ W)
    (hbaseline : q ≤ 3*(10^15 : ℝ) ∨ 0 < gridBest Q U 0)
    (hRS : ∀ t ∈ Icc 20000 q,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min q 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    (clampedRankin Q U 1 : ℝ)/(10^15 : ℝ) ≤ LogDP.normalizedJ P W := by
  have hf := fun i hi => gridCandidate_bound (i := i) hi hprime h5 hPq hS hQlo hQ hmin hqmin
    hU hUlo hUhi hW hRS hfinite
  rcases hbaseline with hcap | hpos
  · have h1 := LogDP.one_unit_baseline_bounded_cutoff hprime h5 hPq hcap
      (one_le_cutoff_of_inputs (by linarith) hU hUlo hW)
    exact clampedRankin_bound h1 (by simpa only [Int.cast_one] using h1) hf
  · exact clampedRankin_one_of_positive_grid
      (LogDP.normalizedJ_bounds (fun p hp => by have := h5 p hp; omega) W).1 hf hpos

theorem clamped_below_bound {P : Finset ℕ} {Q U : Interval} {qmin q u W : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hQ : Contains (10^15) Q qmin) (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q) (hq20 : q < 20000)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hW : q^u ≤ W) :
    (clampedRankin Q U 1 : ℝ)/(10^15 : ℝ) ≤ LogDP.normalizedJ P W := by
  have h1 := LogDP.one_unit_baseline_bounded_cutoff hprime h5 hPq
    (by norm_num; linarith)
    (one_le_cutoff_of_inputs (by linarith) hU hUlo hW)
  exact clampedRankin_bound h1 (by simpa only [Int.cast_one] using h1)
    (fun i hi => below_gridCandidate_bound (i := i) hi hprime h5 hPq hQ hmin hqmin hq20
      hU hUlo hUhi hW)

theorem clampedRankin_inverse {P : Finset ℕ} {Q U : Interval} {base : ℤ} {W : ℝ}
    (h : (clampedRankin Q U base : ℝ)/(10^15 : ℝ) ≤ LogDP.normalizedJ P W) :
    0 < LogDP.normalizedJ P W ∧
      1/LogDP.normalizedJ P W ≤ (10^15 : ℝ)/(clampedRankin Q U base : ℝ) := by
  have hpos : (0 : ℝ) < (clampedRankin Q U base : ℝ)/(10^15 : ℝ) := by
    apply div_pos _ (by norm_num)
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) (clampedRankin_range Q U base).1)
  exact ⟨hpos.trans_le h,by simpa only [one_div_div] using one_div_le_one_div_of_le hpos h⟩

theorem clamped_below_inverse {P : Finset ℕ} {Q U : Interval} {qmin q u W : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hQ : Contains (10^15) Q qmin) (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q) (hq20 : q < 20000)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hW : q^u ≤ W) :
    0 < LogDP.normalizedJ P W ∧
      1/LogDP.normalizedJ P W ≤ (10^15 : ℝ)/(clampedRankin Q U 1 : ℝ) :=
  clampedRankin_inverse
    (clamped_below_bound hprime h5 hPq hQ hmin hqmin hq20 hU hUlo hUhi hW)

end RoundedBranch
end RankinSeries
end Goldbach
