import Goldbach.J0NumericalWeightDecay
import Goldbach.BuchstabDominance

/-! Certified finite Q numerators replace the unrestricted analytic Q envelope
in the actual Selberg weight remainder, for arbitrary M. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace InPlaceDP
open ArithmeticSupports

theorem upsilon_from_Q_normalized_bounds (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W B U : ℝ} (hW : 1 ≤ W)
    (hB : 0 < B) (hlower : B ≤ LogDP.normalizedJ P W) (hupper : Q P W ≤ U) :
    goldbachUpsilon M P W ≤ goldbachDensity M P*U/B := by
  have hJ := goldbach_divisorJ_pos M (fun p hp => (hP p hp).1) hW
  have hU : 0 ≤ U := (Q_nonneg hP W).trans hupper
  have hscaled := hlower.trans (normalizedJ_le_goldbach_normalizedJ M hP (by linarith))
  apply (goldbachUpsilon_le_Q M hP hW).trans
  apply (div_le_div_iff₀ hJ hB).mpr
  calc
    Q P W*B ≤ U*B := mul_le_mul_of_nonneg_right hupper hB.le
    _ ≤ U*(goldbachDensity M P*divisorSum P (goldbachH M) W) :=
      mul_le_mul_of_nonneg_left hscaled hU
    _ = _ := by ring

theorem upsilon_from_Q_normalized_uniform (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W B U : ℝ} (hW : 1 ≤ W)
    (hB : 0 < B) (hlower : B ≤ LogDP.normalizedJ P W) (hupper : Q P W ≤ U) :
    goldbachUpsilon M P W ≤ U/B := by
  apply (upsilon_from_Q_normalized_bounds M hP hW hB hlower hupper).trans
  apply div_le_div_of_nonneg_right _ hB.le
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (goldbachDensity_le_one M (fun p hp => (hP p hp).2)) ((Q_nonneg hP W).trans hupper)

theorem upsilon_square_from_Q_normalized (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W B U : ℝ} (hW : 1 ≤ W)
    (hB : 0 < B) (hlower : B ≤ LogDP.normalizedJ P W) (hupper : Q P W ≤ U) :
    (goldbachUpsilon M P W)^2 ≤ (U/B)^2 := by
  have hu := upsilon_from_Q_normalized_uniform M hP hW hB hlower hupper
  have hn := goldbachUpsilon_nonneg M P W
  nlinarith

end InPlaceDP
end Goldbach
