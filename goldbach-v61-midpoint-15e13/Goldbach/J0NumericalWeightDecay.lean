import Goldbach.J0NumericalEnvelope
import Goldbach.NormalizedWeightComparison

/-! Numerical weight-decay bounds with proved positive lower denominators.
Normalized finite-support certificates apply for every eligible support;
using the unrestricted J0 envelope additionally requires prime coverage. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem goldbachUpsilon_from_scaled_J_lower (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {D L : ℝ} (hL : 0 < L)
    (hlower : L ≤ D*divisorSum P (goldbachH M) W) :
    goldbachUpsilon M P W ≤ D*(W*BQSharp W)/L := by
  have hJ := goldbach_divisorJ_pos M (fun p hp => (hP p hp).1) hW
  have hN : 0 ≤ W*BQSharp W :=
    (Q6Inclusive_nonneg W).trans (Q6Inclusive_le_mul_BQSharp hW)
  apply (goldbachUpsilon_sharp_numerical_bound M hP hW).trans
  apply (div_le_div_iff₀ hJ hL).mpr
  calc
    _ ≤ (W*BQSharp W)*(D*divisorSum P (goldbachH M) W) :=
      mul_le_mul_of_nonneg_left hlower hN
    _ = _ := by ring

theorem goldbachUpsilon_from_J_lower (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {L : ℝ} (hL : 0 < L) (hlower : L ≤ J P W) :
    goldbachUpsilon M P W ≤ goldbachJLoss M P*(W*BQSharp W)/L :=
  goldbachUpsilon_from_scaled_J_lower M hP hW hL
    (hlower.trans (J_le_goldbachJLoss_mul M hP (by linarith)))

/-- Applies to all supports, so it can consume existing Rankin, overlap, and
finite-DP normalized lower certificates without assuming every prime is present. -/
theorem goldbachUpsilon_from_normalizedJ_lower (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {L : ℝ} (hL : 0 < L) (hlower : L ≤ LogDP.normalizedJ P W) :
    goldbachUpsilon M P W ≤ goldbachDensity M P*(W*BQSharp W)/L :=
  goldbachUpsilon_from_scaled_J_lower M hP hW hL
    (hlower.trans (normalizedJ_le_goldbach_normalizedJ M hP (by linarith)))

theorem goldbach_divisorJ_numerical_lower_of_cover (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    (hcover : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ W → p ∈ P) :
    j0Lower W/goldbachJLoss M P ≤ divisorSum P (goldbachH M) W := by
  have hC : 0 < goldbachJLoss M P := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_goldbachJLoss M (fun p hp => (hP p hp).2))
  apply (div_le_iff₀ hC).mpr
  simpa only [mul_comm] using (J_numerical_bounds_of_cover hP hW hcover).1.trans
    (J_le_goldbachJLoss_mul M hP (by linarith))

theorem goldbachUpsilon_fully_numerical_of_cover (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    (hcover : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ W → p ∈ P) :
    goldbachUpsilon M P W ≤ goldbachJLoss M P*(W*BQSharp W)/j0Lower W :=
  goldbachUpsilon_from_J_lower M hP hW (j0Lower_pos W)
    (J_numerical_bounds_of_cover hP hW hcover).1

theorem Q6Inclusive_div_J0_numerical {W : ℝ} (hW : 1 ≤ W) :
    Q6Inclusive W/J0Inclusive W ≤ (W*BQSharp W)/j0Lower W := by
  have hJ : 0 < J0Inclusive W := (j0Lower_pos W).trans_le (J0Inclusive_numerical_bounds hW).1
  calc
    _ ≤ (W*BQSharp W)/J0Inclusive W :=
      div_le_div_of_nonneg_right (Q6Inclusive_le_mul_BQSharp hW) hJ.le
    _ ≤ _ := div_le_div_of_nonneg_left
      ((Q6Inclusive_nonneg W).trans (Q6Inclusive_le_mul_BQSharp hW))
      (j0Lower_pos W) (J0Inclusive_numerical_bounds hW).1

end ArithmeticSupports
end Goldbach
