import TwinJacobsthal.BuchstabRemainderStep
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TwinJacobsthal
open scoped BigOperators

/-- The manuscript normalization, for an actual unnormalized error budget E. -/
noncomputable def buchstabNormalizedError (s z E : ℝ) : ℝ :=
  (Real.log z)^2 * z^(-s) * E

theorem buchstab_rpow_change_scale (s : ℝ) {z b : ℝ} (hz : 1 < z) (hb : 1 < b) :
    b^(s * Real.log z / Real.log b) = z^s := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < b),
    Real.rpow_def_of_pos (by linarith : 0 < z)]
  congr 1
  field_simp [ne_of_gt (Real.log_pos hb)]
  ring

theorem buchstab_rpow_sub_scale (s : ℝ) {z p : ℝ} (hz : 1 < z) (hp : 1 < p) :
    p^(s * Real.log z / Real.log p - 1) = z^s / p := by
  rw [Real.rpow_sub_one (by linarith : p ≠ 0), buchstab_rpow_change_scale s hz hp]

theorem buchstabNormalizedError_eq_div (s z E : ℝ) (hz : 0 ≤ z) :
    buchstabNormalizedError s z E = (Real.log z)^2 / z^s * E := by
  rw [buchstabNormalizedError, Real.rpow_neg hz]
  rfl

theorem buchstabNormalizedError_anchor (s E : ℝ) {z b : ℝ}
    (hz : 1 < z) (hb : 1 < b) :
    buchstabNormalizedError s z E = (Real.log z / Real.log b)^2 *
      buchstabNormalizedError (s * Real.log z / Real.log b) b E := by
  rw [buchstabNormalizedError_eq_div _ _ _ (by linarith),
    buchstabNormalizedError_eq_div _ _ _ (by linarith),
    buchstab_rpow_change_scale s hz hb]
  field_simp [ne_of_gt (Real.log_pos hb)]
  ring

theorem buchstabNormalizedError_subterm (s E : ℝ) {z p : ℝ}
    (hz : 1 < z) (hp : 1 < p) :
    buchstabNormalizedError s z (2 * E) = (2 / p) * (Real.log z / Real.log p)^2 *
      buchstabNormalizedError (s * Real.log z / Real.log p - 1) p E := by
  rw [buchstabNormalizedError_eq_div _ _ _ (by linarith),
    buchstabNormalizedError_eq_div _ _ _ (by linarith),
    buchstab_rpow_sub_scale s hz hp]
  field_simp [ne_of_gt (Real.log_pos hp), ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0 < z) s),
    ne_of_gt (by linarith : 0 < p)]
  ring

theorem buchstabNormalizedError_add (s z A B : ℝ) :
    buchstabNormalizedError s z (A + B) =
      buchstabNormalizedError s z A + buchstabNormalizedError s z B := by
  simp [buchstabNormalizedError, mul_add]

theorem buchstabNormalizedError_nonneg (s : ℝ) {z E : ℝ} (hz : 0 ≤ z) (hE : 0 ≤ E) :
    0 ≤ buchstabNormalizedError s z E := by
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hz _)) hE

theorem buchstabNormalizedError_mono (s : ℝ) {z A B : ℝ} (hz : 0 ≤ z) (h : A ≤ B) :
    buchstabNormalizedError s z A ≤ buchstabNormalizedError s z B := by
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hz _))

theorem buchstabNormalizedError_list_sum {κ : Type*} (s z : ℝ) (xs : List κ) (E : κ → ℝ) :
    buchstabNormalizedError s z (xs.map E).sum =
      (xs.map (fun k => buchstabNormalizedError s z (E k))).sum := by
  induction xs with
  | nil => simp [buchstabNormalizedError]
  | cons x xs ih => simp [buchstabNormalizedError_add, ih]

end TwinJacobsthal
