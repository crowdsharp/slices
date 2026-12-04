import Goldbach.EinIntegral

/-! Exact transformations from the prime-tail integral to the positive Ein
series used by the verified Rankin construction. -/
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace RankinSeries

theorem ein_scaled_sub_eq_integral {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσ : 0 ≤ σ) :
    ein (σ*b)-ein (σ*a) = ∫ x in a..b, (Real.exp (σ*x)-1)/x := by
  by_cases hs : σ = 0
  · simp [hs]
  rw [ein_sub_eq_integral (mul_nonneg hσ ha) (mul_nonneg hσ hb)]
  rw [← intervalIntegral.smul_integral_comp_mul_left (fun x : ℝ => (Real.exp x-1)/x) σ]
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [← mul_div_assoc, mul_div_mul_left _ _ hs]

/-- The ordinary integral appearing in the prime-sum comparison is exactly
the difference of the positive Ein series, for endpoints strictly above one. -/
theorem prime_tail_integral {a b σ : ℝ} (ha : 1 < a) (hb : 1 < b) (hσ : 0 ≤ σ) :
    (∫ t in a..b, ((t^σ)-1)/(t*Real.log t)) =
      ein (σ*Real.log b)-ein (σ*Real.log a) := by
  have hpos : ∀ t ∈ uIcc a b, 1 < t := by
    intro t ht
    exact (lt_min ha hb).trans_le ht.1
  have hder : ∀ t ∈ uIcc a b, HasDerivAt Real.log t⁻¹ t := by
    intro t ht
    exact Real.hasDerivAt_log (by linarith [hpos t ht])
  have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc a b) :=
    continuousOn_id.inv₀ (fun t ht => ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1) (hpos t ht)))
  have hg : ContinuousOn (fun x : ℝ => (Real.exp (σ*x)-1)/x)
      (Real.log '' uIcc a b) := by
    apply ContinuousOn.div
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousOn
      continuousOn_id
    rintro x ⟨t,ht,rfl⟩
    exact ne_of_gt (Real.log_pos (hpos t ht))
  have hchange := intervalIntegral.integral_comp_mul_deriv' hder hinv hg
  rw [ein_scaled_sub_eq_integral (Real.log_pos ha).le (Real.log_pos hb).le hσ]
  rw [← hchange]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht0 : 0 < t := by linarith [hpos t ht]
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos ht0]
  rw [mul_comm (Real.log t) σ]
  ring

/-- The normalized parameter used in precompute_rr_above makes the upper
Ein argument exactly alpha. -/
theorem scaled_prime_tail_integral {p0 z α : ℝ} (hp0 : 1 < p0) (hz : p0 ≤ z) (hα : 0 ≤ α) :
    (∫ t in p0..z, (t^(α/Real.log z)-1)/(t*Real.log t)) =
      ein α-ein ((α/Real.log z)*Real.log p0) := by
  have hz1 : 1 < z := by linarith
  have hl := Real.log_pos hz1
  rw [prime_tail_integral hp0 hz1 (div_nonneg hα hl.le)]
  rw [div_mul_cancel₀ α (ne_of_gt hl)]

/-- A prime-sum comparison in ordinary-integral form now supplies precisely
the remaining analytic input of the uniform Rankin theorem. -/
theorem rankin_candidate_of_integral_tail {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    (hS : smallPrimes ⊆ P) {α zeff z u W E : ℝ} (hα : 0 ≤ α) (hα4 : α ≤ 4)
    (heff : 2000 ≤ zeff) (hz : zeff ≤ z) (hW : z^u ≤ W)
    (htail : LogDP.rankinLog (P \ smallPrimes) (α/Real.log z) ≤
      2*(∫ t in (2000 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+E) :
    1-Real.exp (2*ein α+smallCorrection ((α/Real.log zeff)*Real.log 2000)+E-α*u) ≤
      LogDP.normalizedJ P W := by
  rw [scaled_prime_tail_integral (by norm_num) (heff.trans hz) hα] at htail
  exact uniform_rankin_candidate hP hS hα hα4 heff hz hW htail

/-- The enlarged revision-4 grid (0.6,0.8,...,3.6) remains within the
[0,4] domain of the Ein and correction remainder theorems. -/
theorem revision4_alpha_range {i : ℕ} (hi : i < 16) :
    0 ≤ ((6+2*i : ℕ) : ℝ)/10 ∧ ((6+2*i : ℕ) : ℝ)/10 ≤ 4 := by
  have hiR : (i : ℝ) < 16 := by exact_mod_cast hi
  push_cast
  constructor
  · positivity
  · linarith

end RankinSeries
end Goldbach
