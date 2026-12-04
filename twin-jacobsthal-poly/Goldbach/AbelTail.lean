import Goldbach.RankinRevision4
import Mathlib.NumberTheory.AbelSummation

/-! Weighted partial summation with an explicit cumulative-sum error.
No prime-distribution estimate is assumed globally or introduced as an axiom. -/
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace AbelTail

def partialSum (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

theorem partialSum_mul_integrable (c : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => g t * partialSum c t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact integrableOn_mul_sum_Icc c ha (hg.integrableOn_Icc)

theorem partial_summation (c : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) =
      f b * partialSum c b - f a * partialSum c a -
        ∫ t in a..b, f' t * partialSum c t := by
  have heq : ∀ t ∈ Icc a b, deriv f t = f' t := fun t ht => (hf t ht).deriv
  have hi : IntegrableOn (deriv f) (Icc a b) :=
    hf'.integrableOn_Icc.congr_fun (fun t ht => (heq t ht).symm) measurableSet_Icc
  rw [sum_mul_eq_sub_sub_integral_mul c ha hab (fun t ht => (hf t ht).differentiableAt) hi]
  rw [← intervalIntegral.integral_of_le hab]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  dsimp only
  simp only [heq t ht, partialSum]

/-- A lower cumulative bound throughout the interval and an upper bound at its
right endpoint give a one-sided weighted estimate. The left-endpoint term
cancels against the integral of f', leaving f(b)*(ea+eb). -/
theorem weighted_sum_le (c : ℕ → ℝ) {a b ea eb : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f f' g g' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hf' : ContinuousOn f' (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b) (hpos : ∀ t ∈ Icc a b, 0 ≤ f' t)
    (hlower : ∀ t ∈ Icc a b, g t-ea ≤ partialSum c t)
    (hupper : partialSum c b ≤ g b+eb) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) ≤
      (∫ t in a..b, f t*g' t)+f b*(ea+eb) := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f' volume a b := (hf'.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hgi : IntervalIntegrable g' volume a b := (hg'.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (hfc.mono (by rw [uIcc_of_le hab])) (hgc.mono (by rw [uIcc_of_le hab]))
    (fun t ht => hf t (by simpa [min_eq_left hab, max_eq_right hab] using Ioo_subset_Icc_self ht))
    (fun t ht => hg t (by simpa [min_eq_left hab, max_eq_right hab] using Ioo_subset_Icc_self ht)) hfi hgi
  have hder := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t (by simpa [uIcc_of_le hab] using ht)) hfi
  have hloi : IntervalIntegrable (fun t => f' t*(g t-ea)) volume a b :=
    ((hf'.mul (hgc.sub continuousOn_const)).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hAi := partialSum_mul_integrable c ha hab hf'
  have hmono := intervalIntegral.integral_mono_on hab hloi hAi
    (fun t ht => mul_le_mul_of_nonneg_left (hlower t ht) (hpos t ht))
  have hfg : IntervalIntegrable (fun t => f' t*g t) volume a b :=
    ((hf'.mul hgc).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hexpand : (∫ t in a..b, f' t*(g t-ea)) =
      (∫ t in a..b, f' t*g t)-ea*(f b-f a) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hfg (hfi.mul_const ea), intervalIntegral.integral_mul_const, hder]
    ring
  rw [hexpand] at hmono
  have hleft := mul_le_mul_of_nonneg_left (hlower a ⟨le_rfl,hab⟩) hfa
  have hright := mul_le_mul_of_nonneg_left hupper hfb
  rw [partial_summation c ha hab hf hf', hparts]
  nlinarith

end AbelTail
end Goldbach
