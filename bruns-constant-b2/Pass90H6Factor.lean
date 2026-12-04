import Pass90H6Core
import Pass75Rows

namespace TwinBrunSieve.Certificate90H6
set_option maxRecDepth 4096

theorem factor_quotient {p : ℕ} (hp : Nat.Prime p) (r : ℕ) :
    (rationalH6Factor p ((r:ℚ)/scale):ℝ) = (numerator p r:ℝ)/(denominator p:ℝ) := by
  have hn := hp.two_le
  by_cases h2 : p=2
  · subst p
    norm_num [rationalH6Factor,numerator,denominator,scale] <;> ring
  by_cases h3 : p=3
  · subst p
    norm_num [rationalH6Factor,numerator,denominator,scale] <;> ring
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hp2 : 0<(p:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2<p by omega))
  simp only [rationalH6Factor,numerator,denominator,if_neg h2,if_neg h3]
  push_cast [Nat.cast_sub (show 2≤p from hn)]
  norm_num [scale] <;> field_simp <;> ring

theorem fact_bounds {p r : ℕ} (hp : p.Prime)
    (hc : r^5 ≤ p^2*scale^5 ∧ p^2*scale^5 ≤ (r+1)^5) :
    (numerator p r:ℝ)/(denominator p:ℝ) ≤ 1+h6LocalExcess p ∧
    1+h6LocalExcess p ≤ (numerator p (r+1):ℝ)/(denominator p:ℝ) := by
  have hS : 0<(scale:ℝ) := by norm_num [scale]
  have h1 := Nat.cast_le (α:=ℝ).mpr hc.1
  have h2 := Nat.cast_le (α:=ℝ).mpr hc.2
  push_cast at h1 h2
  have hl : (r:ℝ)/scale ≤ (p:ℝ)^(2/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Real.rpow_nonneg (by positivity) _)
    rw [twoFifths_pow_five (by positivity),div_pow,div_le_iff₀ (pow_pos hS _)]
    exact h1
  have hu : (p:ℝ)^(2/5:ℝ) ≤ ((r+1:ℕ):ℝ)/scale := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
    rw [twoFifths_pow_five (by positivity),div_pow,le_div_iff₀ (pow_pos hS _)]
    exact_mod_cast hc.2
  push_cast at hu
  rw [← factor_quotient hp r,← factor_quotient hp (r+1),one_add_h6LocalExcess_eq_polynomial,
    ← h6FactorPolynomial_rational hp,← h6FactorPolynomial_rational hp]
  push_cast
  exact ⟨h6FactorPolynomial_mono (by positivity) hl,h6FactorPolynomial_mono (Real.rpow_nonneg (by positivity) _) hu⟩

theorem denominator_pos {p : ℕ} (hp : p.Prime) : 0<denominator p := by
  have h := hp.two_le
  by_cases h2 : p=2
  · norm_num [denominator,h2,scale]
  by_cases h3 : p=3
  · norm_num [denominator,h2,h3,scale]
  have hsub : 0<p-2 := by omega
  simp only [denominator,if_neg h2,if_neg h3]
  exact Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) hsub) (by decide)

theorem multiply_bounds {v : ℝ} {l u p r : ℕ} (hp : p.Prime)
    (hl : (l:ℝ) ≤ v) (hu : v ≤ (u:ℝ))
    (hc : r^5 ≤ p^2*scale^5 ∧ p^2*scale^5 ≤ (r+1)^5) :
    ((l*numerator p r/denominator p:ℕ):ℝ) ≤ v*(1+h6LocalExcess p) ∧
    v*(1+h6LocalExcess p) ≤ ((u*numerator p (r+1)/denominator p+1:ℕ):ℝ) := by
  have hd := denominator_pos hp
  have hdR : 0<(denominator p:ℝ) := by exact_mod_cast hd
  obtain ⟨h1,h2⟩ := fact_bounds hp hc
  have ha := Nat.div_mul_le_self (l*numerator p r) (denominator p)
  have hb := Nat.lt_mul_div_succ (u*numerator p (r+1)) hd
  have hlow : ((l*numerator p r/denominator p:ℕ):ℝ) ≤ (l:ℝ)*((numerator p r:ℝ)/denominator p) := by
    rw [← mul_div_assoc,le_div_iff₀ hdR]
    exact_mod_cast ha
  have hhigh : (u:ℝ)*((numerator p (r+1):ℝ)/denominator p) ≤ ((u*numerator p (r+1)/denominator p+1:ℕ):ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ hdR]
    rw [mul_comm (denominator p) (_+1)] at hb
    exact_mod_cast hb.le
  exact ⟨hlow.trans (mul_le_mul hl h1 (div_nonneg (Nat.cast_nonneg _) hdR.le) ((Nat.cast_nonneg l).trans hl)),
    (mul_le_mul hu h2 (by linarith [h6LocalExcess_nonneg p]) (by positivity)).trans hhigh⟩
end TwinBrunSieve.Certificate90H6
