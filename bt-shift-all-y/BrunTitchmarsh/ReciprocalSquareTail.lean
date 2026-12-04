import BrunTitchmarsh.ConvolutionSummability

/-! An elementary reciprocal-square tail bound proved by finite telescoping.
The endpoint and the shift are explicit, avoiding an unverified integral estimate.
-/
namespace BrunTitchmarsh
open Finset

theorem inv_sq_le_inv_sub_inv {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos hx1)).mpr
  have heq : (1 / x - 1 / (x + 1)) * (x + 1) ^ 2 = 1 + 1 / x := by
    field_simp
    ring
  rw [heq]
  have : 0 ≤ 1 / x := by positivity
  linarith

theorem sum_inv_sq_shift_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    (∑ k ∈ range K, 1 / ((k + (N + 1) : ℕ) : ℝ) ^ 2) ≤
      1 / (N : ℝ) - 1 / ((K + N : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hx : (0 : ℝ) < (K : ℝ) + N := by exact_mod_cast (show 0 < K + N by omega)
    have hstep := inv_sq_le_inv_sub_inv hx
    push_cast at ih ⊢
    push_cast at hstep
    convert add_le_add ih hstep using 1 <;> ring

theorem reciprocal_square_tail_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, 1 / ((k + (N + 1) : ℕ) : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  have hs := (summable_nat_add_iff (N + 1)).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  apply hs.tsum_le_of_sum_range_le
  intro K
  exact (sum_inv_sq_shift_le hN K).trans (sub_le_self _ (by positivity))

/-- A signed series dominated termwise by reciprocal squares has this tail bound. -/
theorem abs_tail_le_inv {f : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ 1 / (n : ℝ) ^ 2) {N : ℕ} (hN : 1 ≤ N) :
    |∑' k : ℕ, f (k + (N + 1))| ≤ 1 / (N : ℝ) := by
  have hs := (summable_nat_add_iff (N + 1)).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have h := tsum_of_norm_bounded (f := fun k : ℕ => f (k + (N + 1))) hs.hasSum (fun k => by
    simpa only [Real.norm_eq_abs] using hf (k + (N + 1)))
  exact h.trans (reciprocal_square_tail_le hN)

end BrunTitchmarsh
