import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted partial summation with an explicit cumulative-sum error.
No prime-distribution estimate is assumed globally or introduced as an axiom. -/
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Subcubic
namespace AbelTail

def partialSum (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

theorem partialSum_sub (c : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    partialSum c b - partialSum c a = ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k := by
  have hs : Finset.Icc 0 ⌊a⌋₊ ⊆ Finset.Icc 0 ⌊b⌋₊ := by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans (Nat.floor_le_floor hab)⟩
  have he : Finset.Icc 0 ⌊b⌋₊ \ Finset.Icc 0 ⌊a⌋₊ = Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hh := Finset.sum_sdiff (f := c) hs
  rw [he] at hh
  unfold partialSum
  linarith

theorem partialSum_mul_integrable (c : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => g t * partialSum c t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  classical
  have hi : IntegrableOn
      (fun t => ∑ k ∈ Finset.Icc 0 ⌊b⌋₊,
        (Ici (k : ℝ)).indicator (fun t => g t * c k) t) (Icc a b) := by
    apply integrable_finset_sum
    intro k hk
    exact (hg.integrableOn_Icc.mul_const (c k)).indicator measurableSet_Ici
  apply hi.congr_fun _ measurableSet_Icc
  intro t ht
  have ht0 : 0 ≤ t := ha.trans ht.1
  have hfilter : (Finset.Icc 0 ⌊b⌋₊).filter (fun k : ℕ => (k : ℝ) ≤ t) =
      Finset.Icc 0 ⌊t⌋₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h0, _⟩, hkt⟩
      exact ⟨h0, (Nat.le_floor_iff ht0).mpr hkt⟩
    · rintro ⟨h0, hkt⟩
      exact ⟨⟨h0, hkt.trans (Nat.floor_le_floor ht.2)⟩,
        (Nat.le_floor_iff ht0).mp hkt⟩
  simp only [Set.indicator_apply, Set.mem_Ici]
  calc
    (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, if (k : ℝ) ≤ t then g t * c k else 0) =
        g t * (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, if (k : ℝ) ≤ t then c k else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [mul_ite, mul_zero]
    _ = g t * partialSum c t := by rw [← Finset.sum_filter, hfilter]; rfl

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

/-- Increasing weights need only upper bounds for all terminal subintervals.
The cumulative comparison is shifted to agree at the right endpoint; its
unknown additive constant disappears on differentiation. -/
theorem weighted_sum_le_of_tail_bound (c : ℕ → ℝ) {a b E : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {f f' g g' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hf' : ContinuousOn f' (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b) (hpos : ∀ t ∈ Icc a b, 0 ≤ f' t)
    (htail : ∀ t ∈ Icc a b,
      partialSum c b - partialSum c t ≤ g b - g t + E) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) ≤
      (∫ t in a..b, f t * g' t) + f b * E := by
  have h := weighted_sum_le c ha hab (ea := 0) (eb := E)
    (g := fun t => g t + partialSum c b - g b - E) hf
    (fun t ht => (((hg t ht).add_const _).sub_const _).sub_const _) hf' hg'
    hfa hfb hpos
    (fun t ht => by dsimp only; linarith [htail t ht])
    (by dsimp only; linarith)
  simpa only [zero_add] using h

end AbelTail
end Subcubic
end
