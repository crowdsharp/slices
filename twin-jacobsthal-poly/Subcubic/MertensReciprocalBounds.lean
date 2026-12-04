import Subcubic.GreavesLogProof
import Oppermann.PublishedSieveInputs

/-! Reciprocal-prime and weighted bounds derived from the existing partial
Mertens proposition. The error is constant in the endpoints; this does not
prove the distinct shrinking-error `ReciprocalPrimeInput`. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem mertens_euler_factor_pos {p : ℕ} (hp : p.Prime) :
    0 < (1 - 1/(p : ℝ))⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr hp1))

theorem mertens_reciprocal_le_log_factor {p : ℕ} (hp : p.Prime) :
    1/(p : ℝ) ≤ Real.log ((1-1/(p : ℝ))⁻¹) := by
  have hpos := inv_pos.mp (mertens_euler_factor_pos hp)
  have h := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_inv]
  linarith

theorem mertens_reciprocal_sum_le_log_product (a b : ℝ) :
    (∑ p ∈ primeWindow a b, 1/(p : ℝ)) ≤ Real.log (partialMertensProduct a b) := by
  rw [partialMertensProduct, Real.log_prod]
  · exact Finset.sum_le_sum (fun p hp =>
      mertens_reciprocal_le_log_factor (mem_primeWindow.mp hp).1)
  · intro p hp
    exact (mertens_euler_factor_pos (mem_primeWindow.mp hp).1).ne'

theorem mertens_reciprocal_prime_sum_log {Z ε a b : ℝ}
    (hmertens : PartialMertensInput Z ε) (hε : 0 ≤ ε)
    (hZ : Z ≤ b) (ha : 3 ≤ a) (hab : a < b) :
    (∑ p ∈ primeWindow a b, 1/(p : ℝ)) <
      Real.log (Real.log b)-Real.log (Real.log a)+Real.log (1+ε) := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := ha1.trans hab
  have hp : 0 < partialMertensProduct a b := by
    apply Finset.prod_pos
    intro p hp
    exact mertens_euler_factor_pos (mem_primeWindow.mp hp).1
  have h := Real.log_lt_log hp (hmertens b a hZ ha hab)
  rw [Real.log_div (mul_pos (by linarith) (Real.log_pos hb1)).ne'
      (Real.log_pos ha1).ne',
    Real.log_mul (by linarith : 1+ε ≠ 0) (Real.log_pos hb1).ne'] at h
  linarith [mertens_reciprocal_sum_le_log_product a b]

theorem mertens_reciprocal_prime_sum {Z ε a b : ℝ}
    (hmertens : PartialMertensInput Z ε) (hε : 0 ≤ ε)
    (hZ : Z ≤ b) (ha : 3 ≤ a) (hab : a < b) :
    (∑ p ∈ primeWindow a b, 1/(p : ℝ)) <
      Real.log (Real.log b)-Real.log (Real.log a)+ε := by
  have he := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+ε)
  have h := mertens_reciprocal_prime_sum_log hmertens hε hZ ha hab
  linarith

/-- The single error at the lower endpoint includes weights vanishing above. -/
theorem mertens_nonnegative_weighted_prime_bound {Z ε z y : ℝ}
    (hmertens : PartialMertensInput Z ε) (hε : 0 ≤ ε)
    (hZ : Z ≤ z) (hz : 3 ≤ z) (hzy : z < y) {φ φ' : ℝ → ℝ}
    (hnonneg : ∀ t ∈ Set.Icc z y, 0 ≤ φ t)
    (hanti : AntitoneOn φ (Set.Icc z y))
    (hderiv : ∀ t ∈ Set.Icc z y, HasDerivAt φ (φ' t) t)
    (hcont : ContinuousOn φ' (Set.Icc z y)) :
    (∑ p ∈ primeWindow z y, φ p / p) ≤
      (∫ t in z..y, φ t / (t * Real.log t)) + ε * φ z := by
  have hz1 : 1 < z := by linarith
  have hg := continuousOn_logDensity (y := y) hz1
  have hc : ContinuousOn φ (Set.Icc z y) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have h := partialSummation_zero_endpoint_limit (c := fun p => 1/(p : ℝ))
    ((hc.mul hg).intervalIntegrable_of_Icc hzy.le) (hg.intervalIntegrable_of_Icc hzy.le)
    (E := ε) (M := φ z) (S := primeWindow z y) (φ := φ) (by
      intro η hη
      exact greaves_log_input z y ε (fun t => φ t + η) φ' hz1 hzy hε
        (fun a b hza hab _ => (mertens_reciprocal_prime_sum hmertens hε
          ((hZ.trans hza).trans hab.le) (hz.trans hza) hab).le)
        (fun t ht => add_pos_of_nonneg_of_pos (hnonneg t ht) hη)
        (fun a ha b hb hab => add_le_add_right (hanti ha hb hab) η)
        (fun t ht => (hderiv t ht).add_const η) hcont)
  simpa only [logDensity, one_div_mul_eq_div, mul_one_div] using h

end Subcubic
