import Goldbach.J0NumericalWeightDecay
import Goldbach.RankinBaselineCertified

/-! The actual fixed-point Rankin stage now supplies the general-M Upsilon
bound. Below 20000 no prime-distribution premise is needed; above it the two
existing prime-distribution premises are retained explicitly. -/
open Set
noncomputable section
namespace Goldbach
namespace RankinSeries
namespace RoundedBranch
open FixedPoint Evaluation ArithmeticSupports

theorem clampedRankin_scaled_pos (Q U : Interval) (base : ℤ) :
    0 < (clampedRankin Q U base : ℝ)/(10^15 : ℝ) := by
  apply div_pos _ (by norm_num)
  exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) (clampedRankin_range Q U base).1

theorem goldbachUpsilon_from_clampedRankin (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {Q U : Interval} {base : ℤ}
    (hcertificate : (clampedRankin Q U base : ℝ)/(10^15 : ℝ) ≤ LogDP.normalizedJ P W) :
    goldbachUpsilon M P W ≤ goldbachDensity M P*(W*BQSharp W)/
      ((clampedRankin Q U base : ℝ)/(10^15 : ℝ)) :=
  goldbachUpsilon_from_normalizedJ_lower M hP hW (clampedRankin_scaled_pos Q U base) hcertificate

theorem goldbachUpsilon_clamped_below (M : ℕ) {P : Finset ℕ}
    {Q U : Interval} {qmin q u W : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hQ : Contains (10^15) Q qmin) (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q) (hq20 : q < 20000)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hW : q^u ≤ W) :
    goldbachUpsilon M P W ≤ goldbachDensity M P*(W*BQSharp W)/
      ((clampedRankin Q U 1 : ℝ)/(10^15 : ℝ)) := by
  apply goldbachUpsilon_from_clampedRankin M (fun p hp => ⟨hprime p hp, h5 p hp⟩)
    (one_le_cutoff_of_inputs (by linarith) hU hUlo hW)
  exact clamped_below_bound hprime h5 hPq hQ hmin hqmin hq20 hU hUlo hUhi hW

theorem goldbachUpsilon_clamped_precomputed (M : ℕ) {P : Finset ℕ}
    {Q U : Interval} {qmin q u W B : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hS : 20000 ≤ q → Cutoff.primes 20000 ⊆ P)
    (hQlo : 0 < Q.lo) (hQ : Contains (10^15) Q qmin) (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hW : q^u ≤ W) (hbaseline : q ≤ 3*(10^15 : ℝ) ∨ 0 < gridBest Q U 0)
    (hRS : ∀ t ∈ Icc 20000 q,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min q 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    goldbachUpsilon M P W ≤ goldbachDensity M P*(W*BQSharp W)/
      ((clampedRankin Q U 1 : ℝ)/(10^15 : ℝ)) := by
  apply goldbachUpsilon_from_clampedRankin M (fun p hp => ⟨hprime p hp, h5 p hp⟩)
    (one_le_cutoff_of_inputs (by linarith) hU hUlo hW)
  exact clamped_precomputed_bound hprime h5 hPq hS hQlo hQ hmin hqmin hU hUlo hUhi
    hW hbaseline hRS hfinite

end RoundedBranch
end RankinSeries
end Goldbach
