import BrunTitchmarsh.SquarefreeEnvelope

/-! Universal coarse discrepancy and squarefree/upsilon envelopes.
These establish the analytic structure for every positive modulus. They do not
replace the manuscript's sharper numerical constants or transition certificates.
-/
namespace BrunTitchmarsh
open Finset

theorem prefixCount_nonneg (M N : ℕ) : 0 ≤ prefixCount M N :=
  sum_nonneg (fun i _ => indicator_nonneg M (i + 1))

theorem prefixCount_mono (M : ℕ) {a b : ℕ} (h : a ≤ b) :
    prefixCount M a ≤ prefixCount M b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => indicator_nonneg M (i + 1))

theorem scaledError_coarse_bounds {M r : ℕ} (hM : 0 < M) (hr : r < M) :
    -(mass M) * ((M : ℤ) - 1) ≤ scaledError M r ∧
      scaledError M r ≤ (M : ℤ) * mass M := by
  have hc0 := prefixCount_nonneg M r
  have hcm : prefixCount M r ≤ mass M := prefixCount_mono M hr.le
  have hm0 : 0 ≤ mass M := prefixCount_nonneg M M
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hrM : (r : ℤ) ≤ (M : ℤ) - 1 := by omega
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  unfold scaledError
  constructor <;> nlinarith

/-- Every positive wheel has discrepancy at most φ(M). -/
theorem realError_abs_le_totient {M : ℕ} (hM : 0 < M) {X : ℝ} (hX : 0 ≤ X) :
    |realError M X| ≤ (M.totient : ℝ) := by
  have hm : 0 < mass M := by
    rw [mass_eq_totient]
    exact_mod_cast (Nat.totient_pos.mpr hM)
  have h := realError_bounds hM hm (fun r : Fin M => scaledError_coarse_bounds hM r.isLt) hX
  simp only [mass_eq_totient] at h
  push_cast at h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hlo := (div_lt_iff₀ hMr).mp h.1
  have hhi := (le_div_iff₀ hMr).mp h.2
  rw [abs_le]
  constructor
  · apply le_of_lt
    apply (mul_lt_mul_iff_left₀ hMr).mp
    nlinarith
  · apply (mul_le_mul_iff_left₀ hMr).mp
    nlinarith

/-- Unconditional squarefree envelope for every positive modulus. -/
theorem squarefreeCount_error_unconditional {M : ℕ} (hM : 0 < M) {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount M X - squarefreeDensity M * X| ≤
      ((M.totient : ℝ) + 2 * density M) * Real.sqrt X :=
  squarefreeCount_error_of_wheel (Nat.ne_of_gt hM) (by positivity)
    (fun _ ht => realError_abs_le_totient hM ht) hX

/-- Unconditional contour-free O(sqrt W) envelope, with an explicit coarse
coefficient. There are no squarefree-estimate or convergence hypotheses. -/
theorem upsilonSum_error_unconditional {M : ℕ} (hM : 0 < M) {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - upsilonDensity M * W| ≤
      max ((M.totient : ℝ) + 2 * density M) (squarefreeDensity M) *
        Real.sqrt W * convolutionHalfMass M :=
  upsilonSum_error_bound_density (Nat.ne_of_gt hM)
    (fun _ hX => squarefreeCount_error_unconditional hM hX) hW

end BrunTitchmarsh
