import TwinBrunSieve.DivisorHyperbola
import TwinBrunSieve.ConvolutionRemainder
import TwinBrunSieve.H6RationalPowers

/-! Sound finite-cell certificates for the actual divisor-sum error. Every
coefficient enclosure is a visible hypothesis. -/
namespace TwinBrunSieve

/-- Monotonicity in all three entries in the nonnegative logarithm range. -/
theorem divisorLogPolynomial_le_of_box {b₀ b₁ c₀ c₁ t₀ t₁ : ℝ}
    (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b₁) (hc : c₀ ≤ c₁)
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) :
    divisorLogPolynomial b₀ c₀ t₀ ≤ divisorLogPolynomial b₁ c₁ t₁ := by
  have hbt := mul_le_mul hb ht ht₀ (hb₀.trans hb)
  have hsq := sq_le_sq₀ ht₀ (ht₀.trans ht)
  unfold divisorLogPolynomial
  nlinarith [hsq.mpr ht]

/-- An entire half-open cell is bounded from the two enclosing log values. -/
theorem divisorLogError_cell_abs {N : ℕ} {x b c bL bU cL cU l u e : ℝ}
    (hN : 1 ≤ N) (hxL : (N : ℝ) ≤ x) (hxU : x < (N : ℝ)+1)
    (hbL : 0 ≤ bL) (hb : bL ≤ b ∧ b ≤ bU) (hc : cL ≤ c ∧ c ≤ cU)
    (hl0 : 0 ≤ l) (hl : l ≤ Real.log (N : ℝ))
    (hu : Real.log ((N : ℝ)+1) ≤ u)
    (heL : (divisorWeightedPartial N : ℝ)-divisorLogPolynomial bL cL l ≤ e)
    (heU : divisorLogPolynomial bU cU u-(divisorWeightedPartial N : ℝ) ≤ e) :
    |divisorLogError b c x| ≤ e := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hx0 := hN0.trans_le hxL
  have hlx := hl.trans (Real.log_le_log hN0 hxL)
  have hxu := (Real.log_le_log hx0 hxU.le).trans hu
  have hpL := divisorLogPolynomial_le_of_box hbL hb.1 hc.1 hl0 hlx
  have hpU := divisorLogPolynomial_le_of_box (hbL.trans hb.1) hb.2 hc.2
    (hl0.trans hlx) hxu
  rw [divisorLogError, weightedDivisorSum_on_cell hxL hxU]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Convert a uniform cell error into the desired negative-power bound. -/
theorem divisor_error_power_transfer {x e q C : ℝ} (hx : 0 < x)
    (he : 0 ≤ e) (herr : |divisorLogError b c x| ≤ e)
    (hpow : x^(2/5 : ℝ) ≤ q) (hC : e*q ≤ C) :
    |divisorLogError b c x| ≤ C*x^(-(2/5 : ℝ)) := by
  have hp : 0 < x^(2/5 : ℝ) := Real.rpow_pos_of_pos hx _
  have hprod : |divisorLogError b c x| *x^(2/5 : ℝ) ≤ C :=
    (mul_le_mul_of_nonneg_right herr hp.le).trans
      ((mul_le_mul_of_nonneg_left hpow he).trans hC)
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ hp).mpr hprod

/-- Rational certificate data imply a bound for every real point in a cell.
The table generator is not part of the trusted proof. -/
theorem divisorLogError_rational_cell {N : ℕ} {x b c : ℝ}
    {bL bU cL cU l u e q C : ℚ}
    (hN : 1 ≤ N) (hxL : (N : ℝ) ≤ x) (hxU : x < (N : ℝ)+1)
    (hbL : 0 ≤ bL) (hb : (bL : ℝ) ≤ b ∧ b ≤ (bU : ℝ))
    (hc : (cL : ℝ) ≤ c ∧ c ≤ (cU : ℝ))
    (hl0 : 0 ≤ l) (hl : (l : ℝ) ≤ Real.log (N : ℝ))
    (hu : Real.log ((N : ℝ)+1) ≤ (u : ℝ))
    (he : 0 ≤ e) (hq : 0 ≤ q)
    (heL : divisorWeightedPartial N-(l^2/2+bL*l+cL) ≤ e)
    (heU : (u^2/2+bU*u+cU)-divisorWeightedPartial N ≤ e)
    (hroot : ((N+1 : ℕ) : ℚ)^2 ≤ q^5) (hbudget : e*q ≤ C) :
    |divisorLogError b c x| ≤ (C : ℝ)*x^(-(2/5 : ℝ)) := by
  have hx0 : 0 < x := lt_of_lt_of_le
    (by exact_mod_cast (show 0<N by omega)) hxL
  have herr := divisorLogError_cell_abs (e := (e : ℝ)) hN hxL hxU
    (by exact_mod_cast hbL) hb hc (by exact_mod_cast hl0) hl hu
    (by unfold divisorLogPolynomial; exact_mod_cast heL)
    (by unfold divisorLogPolynomial; exact_mod_cast heU)
  have hp := (Real.rpow_le_rpow hx0.le hxU.le (by norm_num : (0 : ℝ) ≤ 2/5)).trans
    (by simpa using rational_twoFifths_upper hq hroot)
  exact divisor_error_power_transfer hx0 (by exact_mod_cast he) herr hp
    (by exact_mod_cast hbudget)

end TwinBrunSieve
