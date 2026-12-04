import Goldbach.J0EndpointTransfer
import TwinJacobsthal.ContourPolynomialAsymptotics

/-! The companion's proved polynomial expansion now applies to the actual
inclusive J0 sum. The finite error constant remains symbolic; no unverified
numerical replacement of it is made here. -/
open scoped Topology
open Filter Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem G2MainPolynomial_continuousAt {W : ℝ} (hW : W ≠ 0) :
    ContinuousAt TwinJacobsthal.G2MainPolynomial W := by
  unfold TwinJacobsthal.G2MainPolynomial
  exact ((continuousAt_const.mul ((Real.continuousAt_log hW).pow 2)).add
    (continuousAt_const.mul (Real.continuousAt_log hW))).add continuousAt_const

/-- The same error constant and the same unshifted real argument are retained. -/
theorem J0Inclusive_polynomial_error {W : ℝ} (hW : 0 < W) :
    |J0Inclusive W - TwinJacobsthal.G2MainPolynomial W| ≤
      TwinJacobsthal.gContourAsymptoticConstant * W ^ (-(1/4 : ℝ)) := by
  apply J0Inclusive_error_of_strict hW.le
    (G2MainPolynomial_continuousAt hW.ne').continuousWithinAt
    (continuousAt_const.mul
      (Real.continuousAt_rpow_const W (-(1/4 : ℝ)) (Or.inl hW.ne'))).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact TwinJacobsthal.G2_polynomial_error (hW.trans hx)

theorem J0Inclusive_polynomial_bounds {W : ℝ} (hW : 0 < W) :
    TwinJacobsthal.G2MainPolynomial W -
        TwinJacobsthal.gContourAsymptoticConstant * W ^ (-(1/4 : ℝ)) ≤ J0Inclusive W ∧
      J0Inclusive W ≤ TwinJacobsthal.G2MainPolynomial W +
        TwinJacobsthal.gContourAsymptoticConstant * W ^ (-(1/4 : ℝ)) := by
  have h := abs_le.mp (J0Inclusive_polynomial_error hW)
  constructor <;> linarith

/-- The finite prime-support sum inherits the upper envelope without a coverage
assumption. A lower envelope requires all relevant primes to be present. -/
theorem J_polynomial_upper {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 < W) :
    J P W ≤ TwinJacobsthal.G2MainPolynomial W +
      TwinJacobsthal.gContourAsymptoticConstant * W ^ (-(1/4 : ℝ)) :=
  (J_le_J0Inclusive hP hW.le).trans (J0Inclusive_polynomial_bounds hW).2

theorem J_polynomial_error_of_cover {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 < W)
    (hcover : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ W → p ∈ P) :
    |J P W - TwinJacobsthal.G2MainPolynomial W| ≤
      TwinJacobsthal.gContourAsymptoticConstant * W ^ (-(1/4 : ℝ)) := by
  rw [J_eq_J0Inclusive_of_cover hP hW.le hcover]
  exact J0Inclusive_polynomial_error hW

theorem J_roughPrimes_polynomial_error {W : ℝ} (hW : 0 < W) :
    |J (roughPrimes (⌊W⌋₊ + 1)) W - TwinJacobsthal.G2MainPolynomial W| ≤
      TwinJacobsthal.gContourAsymptoticConstant * W ^ (-(1/4 : ℝ)) := by
  rw [← J0Inclusive_eq_roughPrimes hW.le]
  exact J0Inclusive_polynomial_error hW

theorem jFinite_polynomial_error {N : ℕ} (hN : 0 < N) :
    |(PaperAudit.jFinite N : ℝ) - TwinJacobsthal.G2MainPolynomial N| ≤
      TwinJacobsthal.gContourAsymptoticConstant * (N : ℝ) ^ (-(1/4 : ℝ)) := by
  rw [← J0Inclusive_nat]
  exact J0Inclusive_polynomial_error (by exact_mod_cast hN)

end ArithmeticSupports
end Goldbach
