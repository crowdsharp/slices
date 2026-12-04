import TwinJacobsthal.Pass110Normalization

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass111
open Goldbach.LogDP
noncomputable section

def plusProduct (Q : Finset ℕ) : ℝ := ∏ p ∈ Q, (1+1/(p:ℝ))

theorem plusProduct_nonneg (Q : Finset ℕ) : 0 ≤ plusProduct Q := by
  unfold plusProduct
  exact Finset.prod_nonneg (fun p _ => by positivity)

theorem plusProduct_subproduct {Q d : Finset ℕ} (hd : d ⊆ Q) :
    plusProduct d ≤ plusProduct Q := by
  unfold plusProduct
  have hrest : 1 ≤ ∏ p ∈ Q \ d, (1+1/(p:ℝ)) := by
    calc
      1 = ∏ _p ∈ Q \ d, (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num) (fun p _ => by
        have hi : 0 ≤ 1/(p:ℝ) := by positivity
        linarith only [hi])
  have hnon : 0 ≤ ∏ p ∈ d, (1+1/(p:ℝ)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  calc
    _ ≤ (∏ p ∈ Q \ d, (1+1/(p:ℝ)))*(∏ p ∈ d, (1+1/(p:ℝ))) :=
      le_mul_of_one_le_left hnon hrest
    _ = _ := Finset.prod_sdiff hd

/-- A primewise inequality controls the complete square of the auxiliary
Euler product, with no asymptotic estimate. -/
theorem plusProduct_square_density {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p) :
    (plusProduct Q)^2 * Goldbach.LogDP.sieveDensity Q ≤ 1 := by
  unfold plusProduct Goldbach.LogDP.sieveDensity
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_one
  · intro p hp
    exact mul_nonneg (sq_nonneg _) (density_factor_pos (by have := hQ p hp; omega)).le
  · intro p hp
    have hpR : (5:ℝ) ≤ p := by exact_mod_cast hQ p hp
    have hp0 : (0:ℝ) < p := by linarith
    have hi : 0 ≤ 1/(p:ℝ) := by positivity
    have he : (1+1/(p:ℝ))^2*(1-2/(p:ℝ)) =
        1-3*(1/(p:ℝ))^2-2*(1/(p:ℝ))^3 := by ring
    rw [he]
    nlinarith [sq_nonneg (1/(p:ℝ)), pow_nonneg hi 3]

theorem divisor_plus_le {Q d : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p)
    {x : ℝ} (hd : d ∈ selbergDivisorFamily Q x) :
    (∏ p ∈ d, (1+(p:ℝ))) ≤ x * plusProduct Q := by
  have hdQ := (mem_selbergDivisorFamily.mp hd).1
  have hdx : (∏ p ∈ d, (p:ℝ)) < x := by
    simpa only [Nat.cast_prod] using (mem_selbergDivisorFamily.mp hd).2
  have he : (∏ p ∈ d, (1+(p:ℝ))) = (∏ p ∈ d, (p:ℝ))*plusProduct d := by
    unfold plusProduct
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p:ℝ) ≠ 0 := by
      exact_mod_cast (show p ≠ 0 by have := hQ p (hdQ hp); omega)
    field_simp
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left (plusProduct_subproduct hdQ)
    (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p))).trans
  exact mul_le_mul_of_nonneg_right hdx.le (plusProduct_nonneg Q)

/-- The ratio is an average of divisor products, so every summand can be
bounded before division by the positive Selberg mass. -/
theorem selberg_ratio_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p)
    {x : ℝ} (hx : 1 < x) :
    (selbergQ6 Q x:ℝ)/(selbergG2 Q x:ℝ) ≤ x * plusProduct Q := by
  have hg : (0:ℝ) < selbergG2 Q x := by exact_mod_cast selbergG2_pos hQ hx
  apply (div_le_iff₀ hg).mpr
  unfold selbergQ6 selbergG2 selbergMajorant selbergMass
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hw : (0:ℝ) ≤ selbergPrimeMass d := by
    exact_mod_cast (selbergPrimeMass_pos hQ (mem_selbergDivisorFamily.mp hd).1).le
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (divisor_plus_le hQ hd) hw

/-- A support-uniform squared-ratio bound. The density stays explicit. -/
theorem selberg_ratio_squared_density {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p)
    {x : ℝ} (hx : 1 < x) :
    ((selbergQ6 Q x:ℝ)/(selbergG2 Q x:ℝ))^2 *
      Goldbach.LogDP.sieveDensity Q ≤ x^2 := by
  have hg : (0:ℝ) < selbergG2 Q x := by exact_mod_cast selbergG2_pos hQ hx
  have hqRat : (0:ℚ) ≤ selbergQ6 Q x := by
    unfold selbergQ6 selbergMajorant
    apply Finset.sum_nonneg
    intro d hd
    exact mul_nonneg (selbergPrimeMass_pos hQ (mem_selbergDivisorFamily.mp hd).1).le
      (Finset.prod_nonneg (fun p _ => by positivity))
  have hq : (0:ℝ) ≤ selbergQ6 Q x := by exact_mod_cast hqRat
  have hv := Goldbach.LogDP.sieveDensity_pos (fun p hp => by have := hQ p hp; omega)
  have hb := pow_le_pow_left₀ (div_nonneg hq hg.le) (selberg_ratio_le hQ hx) 2
  have hs := mul_le_mul_of_nonneg_right hb hv.le
  have he := mul_le_mul_of_nonneg_left (plusProduct_square_density hQ) (sq_nonneg x)
  nlinarith only [hs,he]

end
end TwinJacobsthal.Pass111
