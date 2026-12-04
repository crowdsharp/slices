import Goldbach.GridValueData

/-! Substitute the certified numerical grid components into the actual rounded
precomputation, preserving its integer output exactly. -/
open Set
namespace Goldbach
namespace RankinSeries
namespace GridValues
open FixedPoint Evaluation

def errorFromNumerals (i : ℕ) (Q : Interval) : Interval :=
  mulCode (10^15)
    (mulCode (10^15) (rational (10^15) 1 2)
      (sub (expNumeral i) (exact (10^15) 1))) (inverseLogSquares Q)

theorem errorFromNumerals_eq {i : ℕ} (hi : i < 16) (Q : Interval) :
    errorFromNumerals i Q = errorInterval (alphaInput i) Q := by
  simp only [errorFromNumerals,expNumeral_eq hi,Corner.expValue,errorInterval]

def upperFromNumerals (i : ℕ) (Q : Interval) : ℤ :=
  (mulCode (10^15) (exact (10^15) 2) (einNumeral i)).hi+
    tableCorrection (scaledArgument (alphaInput i) Q)+
    (tail24 (10^15) (scaledArgument (alphaInput i) Q)).hi+
    (errorFromNumerals i Q).hi

theorem upperFromNumerals_eq {i : ℕ} (hi : i < 16) (Q : Interval) :
    upperFromNumerals i Q = tableUpperUnits (alphaInput i) Q := by
  simp only [upperFromNumerals,einNumeral_eq hi,errorFromNumerals_eq hi,tableUpperUnits]

def precomputeFromNumerals (i : ℕ) (Q : Interval) : ℤ :=
  if Corner.startInt Q < 20000 then
    Corner.raiseCorners (Corner.cornerUnits (alphaInput i) Q) (upperFromNumerals i Q) 30
  else upperFromNumerals i Q

theorem precomputeFromNumerals_eq {i : ℕ} (hi : i < 16) (Q : Interval) :
    precomputeFromNumerals i Q = Corner.precomputeUnits (alphaInput i) Q := by
  simp only [precomputeFromNumerals,upperFromNumerals_eq hi,Corner.precomputeUnits]

theorem precomputeFromNumerals_log_bound {P : Finset ℕ} {i : ℕ} (hi : i < 16)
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
      (precomputeFromNumerals i Q : ℝ)/(10^15 : ℝ) := by
  rw [precomputeFromNumerals_eq hi]
  exact Corner.precompute_grid_bound_certified hi hprime h5 hPq hS hQlo hQ hmin hqmin hRS hfinite

end GridValues
end RankinSeries
end Goldbach
