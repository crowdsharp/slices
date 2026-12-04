import BrunTitchmarsh.DirichletSummatory
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Real.Sqrt

/-! The analytic transfer from a squarefree-count envelope to an upsilon envelope.
The squarefree estimate and weighted absolute summability remain explicit inputs.
The low-X extension, the omitted infinite tail, and the max(κ,A) constant are proved.
-/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem squarefreeCount_eq_zero {M : ℕ} {X : ℝ} (hX : X < 1) :
    squarefreeCount M X = 0 := by
  classical
  simp only [squarefreeCount, Nat.floor_eq_zero.mpr hX, Nat.cast_eq_zero, card_eq_zero]
  ext n
  simp only [mem_sieveSupport, Nat.le_zero, not_mem_empty, iff_false]
  rintro ⟨rfl, hn, _⟩
  exact hn.ne_zero rfl

/-- Extend the input bound below 1; this is what controls the convolution tail. -/
theorem squarefreeCount_error_all {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    {X : ℝ} (hX : 0 ≤ X) :
    |squarefreeCount M X - A * X| ≤ max κ A * Real.sqrt X := by
  by_cases hlarge : 1 ≤ X
  · exact (hQ X hlarge).trans
      (mul_le_mul_of_nonneg_right (le_max_left κ A) (Real.sqrt_nonneg X))
  · have hsmall : X < 1 := lt_of_not_ge hlarge
    rw [squarefreeCount_eq_zero hsmall, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg hA hX)]
    have hxroot : X ≤ Real.sqrt X := by
      nlinarith [Real.sq_sqrt hX, Real.sqrt_nonneg X,
        mul_nonpos_of_nonneg_of_nonpos hX (sub_nonpos.mpr hsmall.le)]
    exact (mul_le_mul_of_nonneg_left hxroot hA).trans
      (mul_le_mul_of_nonneg_right (le_max_right κ A) (Real.sqrt_nonneg X))

theorem summable_div_of_summable_div_sqrt (v : ℕ → ℝ)
    (hv : Summable (fun d : ℕ => |v d| / Real.sqrt d)) :
    Summable (fun d : ℕ => v d / d) := by
  apply Summable.of_norm_bounded _ hv
  intro d
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  by_cases hd : d = 0
  · simp [hd]
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    have hs : Real.sqrt d ≤ (d : ℝ) := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith⟩
    exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hs

theorem convolution_summand_eq_zero {M : ℕ} {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∉ Icc 1 ⌊W⌋₊) :
    convolutionWeight M d * squarefreeCount M (W / d) = 0 := by
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hdf : ⌊W⌋₊ < d := by simpa [mem_Icc, hd1] using hd
    have hWd : W < (d : ℝ) := (Nat.floor_lt hW).mp hdf
    have hdiv : W / (d : ℝ) < 1 := (div_lt_one (by positivity)).mpr hWd
    rw [squarefreeCount_eq_zero hdiv, mul_zero]

theorem upsilonSum_eq_tsum (M : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    upsilonSum M W = ∑' d : ℕ, convolutionWeight M d * squarefreeCount M (W / d) := by
  rw [tsum_eq_sum (s := Icc 1 ⌊W⌋₊) (fun d hd => convolution_summand_eq_zero hW hd)]
  simp only [upsilonSum, sieveUpsilon_convolution, squarefreeCount, Nat.floor_div_natCast]

/-- The convolution tail is included in this bound. It requires only the stated
squarefree envelope and the weighted absolute convergence, not an extra tail hypothesis. -/
theorem upsilonSum_error_bound {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    (hv : Summable (fun d : ℕ => |convolutionWeight M d| / Real.sqrt d))
    {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - A * W * (∑' d : ℕ, convolutionWeight M d / d)| ≤
      max κ A * Real.sqrt W * (∑' d : ℕ, |convolutionWeight M d| / Real.sqrt d) := by
  let v := convolutionWeight M
  have hF : Summable (fun d : ℕ => v d * squarefreeCount M (W / d)) :=
    summable_of_ne_finset_zero (s := Icc 1 ⌊W⌋₊)
      (fun d hd => convolution_summand_eq_zero hW hd)
  have hG := (summable_div_of_summable_div_sqrt v hv).mul_left (A * W)
  have hB := hv.mul_left (max κ A * Real.sqrt W)
  have hb : ∀ d : ℕ,
      ‖v d * squarefreeCount M (W / d) - A * W * (v d / d)‖ ≤
        max κ A * Real.sqrt W * (|v d| / Real.sqrt d) := by
    intro d
    rw [Real.norm_eq_abs]
    have hid : v d * squarefreeCount M (W / d) - A * W * (v d / d) =
        v d * (squarefreeCount M (W / d) - A * (W / d)) := by ring
    rw [hid, abs_mul]
    calc
      _ ≤ |v d| * (max κ A * Real.sqrt (W / d)) :=
        mul_le_mul_of_nonneg_left
          (squarefreeCount_error_all hA hQ (div_nonneg hW (Nat.cast_nonneg d))) (abs_nonneg _)
      _ = _ := by rw [Real.sqrt_div hW]; ring
  have h := tsum_of_norm_bounded hB.hasSum hb
  rw [Real.norm_eq_abs, hF.tsum_sub hG, ← upsilonSum_eq_tsum M hW] at h
  simpa only [tsum_mul_left, v] using h

end BrunTitchmarsh
