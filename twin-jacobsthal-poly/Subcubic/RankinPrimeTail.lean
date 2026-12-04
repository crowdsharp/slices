import Subcubic.IncreasingPrimeSums
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The V=5 Rankin prime-tail estimate, derived from the existing interval
reciprocal-prime input. No cumulative Mertens estimate is added. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem prime_ne_rankin_cutoff (p : ℕ) (hp : p.Prime) : (p : ℝ) ≠ 100000 := by
  intro h
  have he : p = 100000 := by exact_mod_cast h
  subst p
  have ho := hp.eq_two_or_odd
  norm_num at ho

theorem fifthRoot_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => t^(1/5 : ℝ)) ((1/5 : ℝ)*t^(-(4/5 : ℝ))) t := by
  convert Real.hasDerivAt_rpow_const (p := (1/5 : ℝ)) (Or.inl ht.ne') using 1
  norm_num

theorem continuousOn_fifthRoot_deriv {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => (1/5 : ℝ)*t^(-(4/5 : ℝ))) (Set.Icc a b) := by
  apply continuousOn_const.mul
  exact continuousOn_id.rpow_const (fun t ht => Or.inl (ha.trans_le ht.1).ne')

theorem fifthRoot_div_eq_neg_four_fifths {t : ℝ} (ht : 0 < t) :
    t^(1/5 : ℝ) / t = t^(-(4/5 : ℝ)) := by
  rw [← Real.rpow_sub_one ht.ne']
  norm_num

/-- The actual prime sum in Lemma 4.9, including the composite lower endpoint
and excluding the possibly prime upper endpoint. -/
theorem rankin_prime_tail_bound (hprime : ReciprocalPrimeInput)
    {z : ℝ} (hz : 100000 ≤ z) :
    (∑ p ∈ primeWindow 100000 z, (p : ℝ)^(-(4/5 : ℝ))) ≤
      (∫ t in (100000 : ℝ)..z, t^(1/5 : ℝ)/(t*Real.log t)) +
        5*z^(1/5 : ℝ)/(Real.log 100000)^3 := by
  have h := increasing_weighted_prime_bound hprime (by norm_num : (1000 : ℝ)<100000)
    hz prime_ne_rankin_cutoff
    (fun t ht => fifthRoot_hasDerivAt (by linarith [ht.1]))
    (continuousOn_fifthRoot_deriv (by norm_num : (0 : ℝ)<100000))
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _)
    (fun t ht => mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [ht.1]) _))
  have he : (∑ p ∈ primeWindow 100000 z, (p : ℝ)^(1/5 : ℝ)/p) =
      ∑ p ∈ primeWindow 100000 z, (p : ℝ)^(-(4/5 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact fifthRoot_div_eq_neg_four_fifths (by
      have hh := mem_primeWindow.mp hp
      exact_mod_cast hh.1.pos)
  rw [he] at h
  convert h using 1
  ring

/-- Exact logarithmic substitution for the Rankin tail integral. -/
theorem rankin_log_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, t^(1/5 : ℝ)/(t*Real.log t)) =
      ∫ v in Real.log a..Real.log b, Real.exp (v/5)/v := by
  have ht (t : ℝ) (h : t ∈ Set.uIcc a b) : 1 < t := by
    rw [Set.uIcc_of_le hab] at h
    exact ha.trans_le h.1
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt Real.log t⁻¹ t :=
    fun t h => Real.hasDerivAt_log (by linarith [ht t h])
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc a b) :=
    continuousOn_id.inv₀ (fun t h => by change t ≠ 0; linarith [ht t h])
  have hg : ContinuousOn (fun v : ℝ => Real.exp (v/5)/v)
      (Real.log '' Set.uIcc a b) := by
    apply (Real.continuous_exp.comp (continuous_id.div_const 5)).continuousOn.div
      continuousOn_id
    rintro v ⟨t, h, rfl⟩
    exact (Real.log_pos (ht t h)).ne'
  have hs := intervalIntegral.integral_comp_mul_deriv' hd hc hg
  rw [← hs]
  apply intervalIntegral.integral_congr
  intro t h
  have ht0 : 0 < t := by linarith [ht t h]
  dsimp [Function.comp_def]
  rw [Real.rpow_def_of_pos ht0]
  simp only [mul_one_div]
  ring

theorem rankin_prime_tail_bound_log (hprime : ReciprocalPrimeInput)
    {z : ℝ} (hz : 100000 ≤ z) :
    (∑ p ∈ primeWindow 100000 z, (p : ℝ)^(-(4/5 : ℝ))) ≤
      (∫ v in (Real.log 100000)..Real.log z, Real.exp (v/5)/v) +
        5*z^(1/5 : ℝ)/(Real.log 100000)^3 := by
  simpa only [rankin_log_integral (by norm_num : (1 : ℝ)<100000) hz] using
    rankin_prime_tail_bound hprime hz

end Subcubic
