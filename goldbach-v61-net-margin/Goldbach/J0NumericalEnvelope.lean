import Goldbach.J0AnalyticEnvelope
import TwinJacobsthal.GUniformEnvelope

/-! Fully numerical bounds for inclusive J0. These are the certified companion
bounds, not the narrower numerical assertions in Goldbach revision 7. -/
open scoped Topology
open Filter Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

def j0ErrorEnvelope (W : ℝ) : ℝ := min (51/50) ((408/25)*W^(-(1/4 : ℝ)))
def j0PolynomialLower (W : ℝ) : ℝ :=
  (6311570/100000000)*(Real.log W)^2+(51636958/100000000)*Real.log W+48120/100000
def j0PolynomialUpper (W : ℝ) : ℝ :=
  (6311729/100000000)*(Real.log W)^2+(51647055/100000000)*Real.log W+56956/100000
def j0Lower (W : ℝ) : ℝ := max 1 (j0PolynomialLower W-j0ErrorEnvelope W)
def j0Upper (W : ℝ) : ℝ := j0PolynomialUpper W+j0ErrorEnvelope W

theorem J0Inclusive_quarter_power_error {W : ℝ} (hW : 0 < W) :
    |J0Inclusive W-TwinJacobsthal.G2MainPolynomial W| ≤
      (408/25)*W^(-(1/4 : ℝ)) := by
  apply J0Inclusive_error_of_strict hW.le
    (G2MainPolynomial_continuousAt hW.ne').continuousWithinAt
    (continuousAt_const.mul
      (Real.continuousAt_rpow_const W (-(1/4 : ℝ)) (Or.inl hW.ne'))).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact TwinJacobsthal.G2_quarter_power_error_explicit (hW.trans hx)

theorem J0Inclusive_uniform_error {W : ℝ} (hW : 1 ≤ W) :
    |J0Inclusive W-TwinJacobsthal.G2MainPolynomial W| ≤ (51/50 : ℝ) := by
  apply J0Inclusive_error_of_strict (by linarith)
    (G2MainPolynomial_continuousAt (by linarith)).continuousWithinAt
    continuousWithinAt_const
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact TwinJacobsthal.G2_uniform_error_explicit (hW.trans hx.le)

theorem J0Inclusive_numerical_error {W : ℝ} (hW : 1 ≤ W) :
    |J0Inclusive W-TwinJacobsthal.G2MainPolynomial W| ≤ j0ErrorEnvelope W :=
  le_min (J0Inclusive_uniform_error hW) (J0Inclusive_quarter_power_error (by linarith))

theorem J0Inclusive_numerical_expansion {W : ℝ} (hW : 1 ≤ W) :
    ∃ E : ℝ, J0Inclusive W = TwinJacobsthal.gContourLeadingCoefficient*(Real.log W)^2+
      TwinJacobsthal.gContourLogCoefficient*Real.log W+
      TwinJacobsthal.gContourConstantCoefficient+E ∧ |E| ≤ j0ErrorEnvelope W := by
  refine ⟨J0Inclusive W-TwinJacobsthal.G2MainPolynomial W, ?_, J0Inclusive_numerical_error hW⟩
  unfold TwinJacobsthal.G2MainPolynomial
  ring

theorem J0Inclusive_numerical_polynomial_bounds {W : ℝ} (hW : 1 ≤ W) :
    j0PolynomialLower W-j0ErrorEnvelope W ≤ J0Inclusive W ∧
      J0Inclusive W ≤ j0PolynomialUpper W+j0ErrorEnvelope W := by
  have hp := TwinJacobsthal.G2_polynomial_rational_bounds
    (Real.log_nonneg hW) (le_refl (Real.log W)) (le_refl (Real.log W))
  have he := abs_le.mp (J0Inclusive_numerical_error hW)
  unfold j0PolynomialLower j0PolynomialUpper
  constructor <;> linarith

theorem one_le_J0Inclusive {W : ℝ} (hW : 1 ≤ W) : 1 ≤ J0Inclusive W := by
  rw [J0Inclusive_eq_roughPrimes (by linarith)]
  exact one_le_J (fun p hp => ⟨(mem_roughPrimes.mp hp).2.2,
    (mem_roughPrimes.mp hp).2.1⟩) hW

theorem j0Lower_pos (W : ℝ) : 0 < j0Lower W :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)

/-- Positivity is retained even where the polynomial lower estimate is negative. -/
theorem J0Inclusive_numerical_bounds {W : ℝ} (hW : 1 ≤ W) :
    j0Lower W ≤ J0Inclusive W ∧ J0Inclusive W ≤ j0Upper W := by
  exact ⟨max_le (one_le_J0Inclusive hW) (J0Inclusive_numerical_polynomial_bounds hW).1,
    (J0Inclusive_numerical_polynomial_bounds hW).2⟩

theorem J_numerical_upper {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    J P W ≤ j0Upper W :=
  (J_le_J0Inclusive hP (by linarith)).trans (J0Inclusive_numerical_bounds hW).2

theorem J_numerical_bounds_of_cover {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    (hcover : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ W → p ∈ P) :
    j0Lower W ≤ J P W ∧ J P W ≤ j0Upper W := by
  rw [J_eq_J0Inclusive_of_cover hP (by linarith) hcover]
  exact J0Inclusive_numerical_bounds hW

theorem jFinite_numerical_bounds {N : ℕ} (hN : 1 ≤ N) :
    j0Lower N ≤ (PaperAudit.jFinite N : ℝ) ∧
      (PaperAudit.jFinite N : ℝ) ≤ j0Upper N := by
  rw [← J0Inclusive_nat]
  exact J0Inclusive_numerical_bounds (by exact_mod_cast hN)

end ArithmeticSupports
end Goldbach
