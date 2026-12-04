import Goldbach.AbelTail

/-! Inclusive finite windows and weighted cumulative-discrepancy estimates.
The atom at the lower endpoint is retained in the partial-summation identity. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace WindowAbel

def cutCoeff (a : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ := if a ≤ (n : ℝ) then c n else 0

def cumulative (c : ℕ → ℝ) (a t : ℝ) : ℝ := AbelTail.partialSum (cutCoeff a c) t

def weighted (c : ℕ → ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  AbelTail.partialSum (fun n => f n * cutCoeff a c n) b

theorem partialSum_difference (c : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c n) = AbelTail.partialSum c b - AbelTail.partialSum c a := by
  have habf := Nat.floor_mono hab
  have hlo : (Finset.Icc 0 ⌊b⌋₊).filter (fun n => n ≤ ⌊a⌋₊) = Finset.Icc 0 ⌊a⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hhi : (Finset.Icc 0 ⌊b⌋₊).filter (fun n => ¬ n ≤ ⌊a⌋₊) = Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have he := Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 ⌊b⌋₊) (fun n => n ≤ ⌊a⌋₊) c
  rw [hlo, hhi] at he
  unfold AbelTail.partialSum
  linarith

/-- At the initial point only a possible atom at a can remain. -/
theorem weighted_at_left (c : ℕ → ℝ) (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    weighted c f a a = f a * cumulative c a a := by
  unfold weighted cumulative AbelTail.partialSum cutCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : a ≤ (n : ℝ)
  · simp only [if_pos h]
    have he : (n : ℝ) = a := le_antisymm
      ((Nat.le_floor_iff ha).mp (Finset.mem_Icc.mp hn).2) h
    rw [he]
  · simp only [if_neg h, mul_zero]

theorem cumulative_mul_integrable (c : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => g t * cumulative c a t) volume a b :=
  AbelTail.partialSum_mul_integrable (cutCoeff a c) ha hab hg

/-- Inclusive partial summation has no discarded lower-endpoint contribution. -/
theorem weighted_partial_summation (c : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc a b)) :
    weighted c f a b = f b*cumulative c a b - ∫ t in a..b, f' t*cumulative c a t := by
  have hs := partialSum_difference (fun n => f n * cutCoeff a c n) hab
  change (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * cutCoeff a c n) =
    weighted c f a b - weighted c f a a at hs
  rw [weighted_at_left c f ha] at hs
  have hp := AbelTail.partial_summation (cutCoeff a c) ha hab hf hf'
  change (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * cutCoeff a c n) =
    f b*cumulative c a b - f a*cumulative c a a - ∫ t in a..b, f' t*cumulative c a t at hp
  linarith

theorem discrepancy_mul_integrable (c : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f' g : ℝ → ℝ} (hf' : ContinuousOn f' (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => f' t*(cumulative c a t-g t)) volume a b := by
  have hfg := ((hf'.mul hg).mono (by rw [uIcc_of_le hab])).intervalIntegrable (μ := volume)
  simpa only [mul_sub] using (cumulative_mul_integrable c ha hab hf').sub hfg

/-- The error is an endpoint term minus an integral against the cumulative discrepancy. -/
theorem weighted_error_identity (c : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f f' g g' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hf' : ContinuousOn f' (Icc a b)) (hg' : ContinuousOn g' (Icc a b)) (hga : g a = 0) :
    weighted c f a b - (∫ t in a..b, f t*g' t) =
      f b*(cumulative c a b-g b) - ∫ t in a..b, f' t*(cumulative c a t-g t) := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f' volume a b := (hf'.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hgi : IntervalIntegrable g' volume a b := (hg'.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (hfc.mono (by rw [uIcc_of_le hab])) (hgc.mono (by rw [uIcc_of_le hab]))
    (fun t ht => hf t (by simpa [min_eq_left hab, max_eq_right hab] using Ioo_subset_Icc_self ht))
    (fun t ht => hg t (by simpa [min_eq_left hab, max_eq_right hab] using Ioo_subset_Icc_self ht)) hfi hgi
  have hAi := cumulative_mul_integrable c ha hab hf'
  have hfg : IntervalIntegrable (fun t => f' t*g t) volume a b :=
    ((hf'.mul hgc).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hi : (∫ t in a..b, f' t*(cumulative c a t-g t)) =
      (∫ t in a..b, f' t*cumulative c a t) - ∫ t in a..b, f' t*g t := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hAi hfg
  rw [weighted_partial_summation c ha hab hf hf', hparts, hga, mul_zero, hi]
  ring

/-- A nonnegative decreasing weight costs only epsilon times its left value.
No assumption on signs of the discrete coefficients is needed for this transfer. -/
theorem weighted_error_le_left (c : ℕ → ℝ) {a b ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f f' g g' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hf' : ContinuousOn f' (Icc a b)) (hg' : ContinuousOn g' (Icc a b)) (hga : g a = 0)
    (hfb : 0 ≤ f b) (hneg : ∀ t ∈ Icc a b, f' t ≤ 0)
    (herr : ∀ t ∈ Icc a b, |cumulative c a t-g t| ≤ ε) :
    |weighted c f a b - (∫ t in a..b, f t*g' t)| ≤ ε*f a := by
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f' volume a b := (hf'.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hdi := discrepancy_mul_integrable c ha hab hf' hgc
  have hlo := intervalIntegral.integral_mono_on hab (hfi.mul_const ε) hdi
    (fun t ht => mul_le_mul_of_nonpos_left (abs_le.mp (herr t ht)).2 (hneg t ht))
  have hhi := intervalIntegral.integral_mono_on hab hdi (hfi.mul_const (-ε))
    (fun t ht => mul_le_mul_of_nonpos_left (abs_le.mp (herr t ht)).1 (hneg t ht))
  have hder := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t (by simpa [uIcc_of_le hab] using ht)) hfi
  rw [intervalIntegral.integral_mul_const, hder] at hlo hhi
  have hbl := mul_le_mul_of_nonneg_left (abs_le.mp (herr b ⟨hab,le_rfl⟩)).1 hfb
  have hbu := mul_le_mul_of_nonneg_left (abs_le.mp (herr b ⟨hab,le_rfl⟩)).2 hfb
  rw [weighted_error_identity c ha hab hf hg hf' hg' hga]
  apply abs_le.mpr
  constructor <;> nlinarith

end WindowAbel
end Goldbach
