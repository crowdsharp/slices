import Goldbach.CornerGuardBounds

/-! The complete corner/above-cutoff construction with every evaluator guard
proved. Only the stated input conditions and analytic prime estimates remain. -/
open Set
namespace Goldbach
namespace RankinSeries
namespace Corner
open FixedPoint Evaluation PrimeTable

theorem below_precompute_bound_certified {P : Finset ℕ} {A Q : Interval} {α qmin q : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hA : Contains (10^15) A α) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hQ : Contains (10^15) Q qmin) (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hq20 : q < 20000) :
    LogDP.rankinLog P (α/Real.log q) ≤ (precomputeUnits A Q : ℝ)/(10^15 : ℝ) :=
  below_precompute_bound hprime h5 hPq hA (input_range_of_assertions hA hAlo hAhi).1
    hQ hmin hqmin hq20 (fun hb _ hj => checks_certified (contains_ordered hA) hAlo hAhi hb hj)

theorem precompute_log_bound_certified {P : Finset ℕ} {A Q : Interval} {α qmin q B : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hS : 20000 ≤ q → Cutoff.primes 20000 ⊆ P)
    (hA : Contains (10^15) A α) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hQlo : 0 < Q.lo) (hQ : Contains (10^15) Q qmin)
    (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hRS : ∀ t ∈ Icc 20000 q,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min q 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    LogDP.rankinLog P (α/Real.log q) ≤ (precomputeUnits A Q : ℝ)/(10^15 : ℝ) :=
  precompute_log_bound hprime h5 hPq hS hA hAlo hAhi hQlo hQ hmin hqmin
    (fun hb _ hj => checks_certified (contains_ordered hA) hAlo hAhi hb hj) hRS hfinite

theorem precompute_grid_bound_certified {P : Finset ℕ} {i : ℕ} (hi : i < 16)
    {Q : Interval} {qmin q B : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hS : 20000 ≤ q → Cutoff.primes 20000 ⊆ P)
    (hQlo : 0 < Q.lo) (hQ : Contains (10^15) Q qmin)
    (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hRS : ∀ t ∈ Icc 20000 q,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min q 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    LogDP.rankinLog P ((Revision4.alpha i)/Real.log q) ≤
      (precomputeUnits (alphaInput i) Q : ℝ)/(10^15 : ℝ) :=
  precompute_log_bound_certified hprime h5 hPq hS (alphaInput_sound i)
    (alphaInput_assertions hi).1 (alphaInput_assertions hi).2 hQlo hQ hmin hqmin hRS hfinite

end Corner
end RankinSeries
end Goldbach
