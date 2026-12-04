import Goldbach.RankinCoefficientEvaluator

/-! Composition of the checked finite evaluator with the real-valued
revision-4 Rankin theorem. Transcendental input intervals and the two
reciprocal-prime bounds remain explicit hypotheses. -/
open scoped BigOperators
open Set
namespace Goldbach
namespace RankinSeries
namespace Evaluation
open FixedPoint

/-- The high endpoint of 2*Ein + diff_hi + tail24 + error. -/
def upperConstantUnits (s : ℤ) (P : Finset ℕ) (Y : ℕ → Interval)
    (A X E : Interval) : ℤ :=
  (mulCode s (exact s 2) (einEval s A)).hi+
    correctionUnits s P Y X+(tail24 s X).hi+E.hi

theorem upperConstantUnits_bound {s : ℤ} (hs : 0 < s) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) {Y : ℕ → Interval} {y : ℕ → ℝ}
    (hY : ∀ p ∈ P, Contains s (Y p) (y p)) {A X E : Interval} {α x e : ℝ}
    (hA : Contains s A α) (hα : 0 ≤ α) (hα4 : α ≤ 4)
    (hX : Contains s X x) (hx : 0 ≤ x) (hE : Contains s E e) :
    2*ein α+correctionPolynomial P smallWeight y x+24*expTerm x 24+e ≤
      (upperConstantUnits s P Y A X E : ℝ)/(s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  apply (le_div_iff₀ hsR).mpr
  have hein := (mulCode_sound hs (exact_sound s 2) (einEval_sound hs hA hα hα4)).2
  have hcorr := finiteCorrection_bound hs hP hY hX hx
  change _ ≤ ((upperConstantUnits s P Y A X E : ℤ) : ℝ)
  unfold upperConstantUnits
  push_cast at hein hcorr ⊢
  nlinarith [hE.2]

/-- The original construction's finite-recurrence endpoint premise is discharged.
The source logarithm, exponential and error interval bounds are not assumed silently. -/
theorem revision4_upperConstant_bound {s : ℤ} (hs : 0 < s)
    {Y : ℕ → Interval} {A X E : Interval} {α zeff e : ℝ}
    (hY : ∀ p ∈ Cutoff.primes 20000, Contains s (Y p) (Cutoff.ratio 20000 p))
    (hA : Contains s A α) (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff)
    (hX : Contains s X ((α/Real.log zeff)*Real.log 20000)) (hE : Contains s E e) :
    Revision4.upperConstant α zeff e ≤
      (upperConstantUnits s (Cutoff.primes 20000) Y A X E : ℝ)/(s : ℝ) := by
  have hp : ∀ p ∈ Cutoff.primes 20000, 0 < p := by
    intro p hp
    exact (ArithmeticSupports.mem_roughPrimes.mp hp).2.2.pos
  have hx := (Cutoff.scaled_range (p0 := 20000) (by norm_num) hα hα4 heff le_rfl).1
  have hh := upperConstantUnits_bound hs hp hY hA hα hα4 hX hx hE
  simpa only [Revision4.upperConstant, Cutoff.correction, add_assoc] using hh

theorem revision4_log_bound {s : ℤ} (hs : 0 < s) {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {α zeff z B : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hRS : ∀ t ∈ Icc 20000 z,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min z 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t)
    {Y : ℕ → Interval} {A X E : Interval}
    (hY : ∀ p ∈ Cutoff.primes 20000, Contains s (Y p) (Cutoff.ratio 20000 p))
    (hA : Contains s A α)
    (hX : Contains s X ((α/Real.log zeff)*Real.log 20000))
    (hE : Contains s E (PrimeReciprocalTail.uniformError α zeff)) :
    LogDP.rankinLog P (α/Real.log z) ≤
      (upperConstantUnits s (Cutoff.primes 20000) Y A X E : ℝ)/(s : ℝ) :=
  (Revision4.log_bound_of_refined_reciprocal_bounds hprime hP5 hS hα hα4 heff hz hPz hRS hfinite).trans
    (revision4_upperConstant_bound hs hY hA hα hα4 heff hX hE)

end Evaluation
end RankinSeries
end Goldbach
