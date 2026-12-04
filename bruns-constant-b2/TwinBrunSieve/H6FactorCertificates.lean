import TwinBrunSieve.H6RationalPowers
import TwinBrunSieve.H6ProductBounds

namespace TwinBrunSieve
set_option maxHeartbeats 1000000

noncomputable def h6FactorPolynomial (p : ℕ) (x : ℝ) : ℝ :=
  1+|(fiveRoughKernel p : ℝ)| *x+|(fiveRoughKernel (p^2) : ℝ)| *x^2+
    |(fiveRoughKernel (p^3) : ℝ)| *x^3

theorem one_add_h6LocalExcess_eq_polynomial (p : ℕ) :
    1+h6LocalExcess p = h6FactorPolynomial p ((p : ℝ)^(2/5 : ℝ)) := by
  have he (k : ℕ) : ((p : ℝ)^k)^(2/5 : ℝ) = ((p : ℝ)^(2/5 : ℝ))^k := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p),← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    congr 1
    ring
  simp only [h6LocalExcess,kernelAbsWeight,h6FactorPolynomial,Nat.cast_pow,he]
  ring

theorem h6FactorPolynomial_mono {p : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    h6FactorPolynomial p x ≤ h6FactorPolynomial p y := by
  unfold h6FactorPolynomial
  exact add_le_add
    (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)) 1)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 3) (abs_nonneg _))

def rationalH6Factor (p : ℕ) (q : ℚ) : ℚ :=
  if p=2 then 1+q+(1/4)*q^2 else
  if p=3 then 1+(2/3)*q+(1/9)*q^2 else
  1+(4/((p : ℚ)*(p-2)))*q+((3*p+2)/((p : ℚ)^2*(p-2)))*q^2+
    (2/((p : ℚ)^2*(p-2)))*q^3

theorem h6FactorPolynomial_rational {p : ℕ} (hp : p.Prime) (q : ℚ) :
    h6FactorPolynomial p (q : ℝ) = (rationalH6Factor p q : ℝ) := by
  by_cases h2 : p=2
  · subst p
    rcases fiveRoughKernel_two_coefficients with ⟨ha,hb,hc⟩
    norm_num [h6FactorPolynomial,rationalH6Factor,ha,hb,hc,abs_div]
  by_cases h3 : p=3
  · subst p
    rcases fiveRoughKernel_three_coefficients with ⟨ha,hb,hc⟩
    norm_num [h6FactorPolynomial,rationalH6Factor,ha,hb,hc,abs_div]
  have h5 : 5 ≤ p := by
    have hodd := hp.eq_two_or_odd.resolve_left h2
    have hpos := hp.two_le
    omega
  have h5r : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp0 : (0 : ℝ) < p := by linarith
  have hp2 : (0 : ℝ) < (p : ℝ)-2 := by linarith
  rcases fiveRoughKernel_large_prime_coefficients hp h5 with ⟨ha,hb,hc⟩
  simp only [h6FactorPolynomial,rationalH6Factor,if_neg h2,if_neg h3,ha,hb,hc]
  push_cast
  rw [abs_of_pos (by positivity : (0 : ℝ) < 4/((p : ℝ)*((p : ℝ)-2))),
    abs_of_neg (div_neg_of_neg_of_pos (by linarith) (by positivity) :
      -(3*(p : ℝ)+2)/((p : ℝ)^2*((p : ℝ)-2)) < 0),
    abs_of_pos (by positivity : (0 : ℝ) < 2/((p : ℝ)^2*((p : ℝ)-2)))]
  rw [neg_div,neg_neg]

theorem h6LocalFactor_rational_bound {p : ℕ} {q U : ℚ} (hp : p.Prime)
    (hq : 0 ≤ q) (hc : (p : ℚ)^2 ≤ q^5) (hU : rationalH6Factor p q ≤ U) :
    1+h6LocalExcess p ≤ (U : ℝ) := by
  rw [one_add_h6LocalExcess_eq_polynomial]
  have h := h6FactorPolynomial_mono (p:=p) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    (rational_twoFifths_upper hq hc)
  rw [h6FactorPolynomial_rational hp q] at h
  exact h.trans (by exact_mod_cast hU)

end TwinBrunSieve
