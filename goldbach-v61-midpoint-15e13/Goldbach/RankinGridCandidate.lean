import Goldbach.RoundedRankinBranch

/-! Connect the certified precomputation to the lower-bound candidate and
combine the sixteen source alpha entries with any already certified baseline. -/
open Set
namespace Goldbach
namespace RankinSeries
namespace RoundedBranch
open FixedPoint Evaluation GridValues

def gridCandidate (i : ℕ) (Q U : Interval) : ℤ :=
  candidate (alphaInput i) U (precomputeFromNumerals i Q)

theorem gridCandidate_eq {i : ℕ} (hi : i < 16) (Q U : Interval) :
    gridCandidate i Q U = candidate (alphaInput i) U (Corner.precomputeUnits (alphaInput i) Q) := by
  simp only [gridCandidate,precomputeFromNumerals_eq hi]

theorem gridCandidate_bound {P : Finset ℕ} {i : ℕ} (hi : i < 16)
    {Q U : Interval} {qmin q u W B : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hS : 20000 ≤ q → Cutoff.primes 20000 ⊆ P)
    (hQlo : 0 < Q.lo) (hQ : Contains (10^15) Q qmin)
    (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hW : q^u ≤ W)
    (hRS : ∀ t ∈ Icc 20000 q,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min q 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    (gridCandidate i Q U : ℝ)/(10^15 : ℝ) ≤ LogDP.normalizedJ P W := by
  exact candidate_bound (fun p hp => by have := h5 p hp; omega) (by linarith) hW
    (alphaInput_sound i) (alphaInput_assertions hi).1 (alphaInput_assertions hi).2 hU hUlo hUhi
    (precomputeFromNumerals_log_bound hi hprime h5 hPq hS hQlo hQ hmin hqmin hRS hfinite)

theorem below_gridCandidate_bound {P : Finset ℕ} {i : ℕ} (hi : i < 16)
    {Q U : Interval} {qmin q u W : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hQ : Contains (10^15) Q qmin) (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q) (hq20 : q < 20000)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hW : q^u ≤ W) :
    (gridCandidate i Q U : ℝ)/(10^15 : ℝ) ≤ LogDP.normalizedJ P W := by
  rw [gridCandidate_eq hi]
  exact candidate_bound (fun p hp => by have := h5 p hp; omega) (by linarith) hW
    (alphaInput_sound i) (alphaInput_assertions hi).1 (alphaInput_assertions hi).2 hU hUlo hUhi
    (Corner.below_precompute_bound_certified hprime h5 hPq (alphaInput_sound i)
      (alphaInput_assertions hi).1 (alphaInput_assertions hi).2 hQ hmin hqmin hq20)

theorem raiseCandidates_bound (f : ℕ → ℤ) {base : ℤ} {v : ℝ} {n : ℕ}
    (hb : (base : ℝ)/(10^15 : ℝ) ≤ v)
    (hf : ∀ i < n, (f i : ℝ)/(10^15 : ℝ) ≤ v) :
    (Corner.raiseCorners f base n : ℝ)/(10^15 : ℝ) ≤ v := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    have hn := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    rcases le_total (Corner.raiseCorners f base n) (f n) with h | h
    · rw [Corner.raiseCorners,max_eq_right h]
      exact hf n (Nat.lt_succ_self n)
    · rw [Corner.raiseCorners,max_eq_left h]
      exact hn

def gridBest (Q U : Interval) (base : ℤ) : ℤ :=
  Corner.raiseCorners (fun i => gridCandidate i Q U) base 16

theorem gridBest_bound {P : Finset ℕ} {Q U : Interval} {base : ℤ} {qmin q u W B : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hS : 20000 ≤ q → Cutoff.primes 20000 ⊆ P)
    (hQlo : 0 < Q.lo) (hQ : Contains (10^15) Q qmin)
    (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hW : q^u ≤ W) (hbase : (base : ℝ)/(10^15 : ℝ) ≤ LogDP.normalizedJ P W)
    (hRS : ∀ t ∈ Icc 20000 q,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min q 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    (gridBest Q U base : ℝ)/(10^15 : ℝ) ≤ LogDP.normalizedJ P W :=
  raiseCandidates_bound _ hbase (fun _ hi =>
    gridCandidate_bound hi hprime h5 hPq hS hQlo hQ hmin hqmin hU hUlo hUhi hW hRS hfinite)

end RoundedBranch
end RankinSeries
end Goldbach
