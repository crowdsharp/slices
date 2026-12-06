import BrunTitchmarsh.ConvolutionSummability

/-! Elementary reciprocal-three-halves tails by finite telescoping. -/
namespace BrunTitchmarsh
open Finset

theorem inv_mul_sqrt_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    1 / (y * Real.sqrt y) ≤ 1 / (x * Real.sqrt x) := by
  apply one_div_le_one_div_of_le (mul_pos hx (Real.sqrt_pos.mpr hx))
  exact mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _) (lt_of_lt_of_le hx hxy).le

theorem inv_mul_sqrt_step {x : ℝ} (hx : 0 < x) :
    1 / ((x + 1) * Real.sqrt (x + 1)) ≤
      2 * (1 / Real.sqrt x - 1 / Real.sqrt (x + 1)) := by
  let s := Real.sqrt x
  let r := Real.sqrt (x + 1)
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx.le
  have hr2 : r ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hsr : s ≤ r := Real.sqrt_le_sqrt (by linarith)
  have hid : 2 * (1 / s - 1 / r) = 2 / (s * r * (r + s)) := by
    have hrs : (r - s) * (r + s) = 1 := by nlinarith
    have hsr₀ : s * r ≠ 0 := mul_ne_zero hs.ne' hr.ne'
    have hsum : r + s ≠ 0 := (add_pos hr hs).ne'
    calc
      _ = (2 * (r - s)) / (s * r) := by field_simp [hs.ne', hr.ne'] <;> ring
      _ = _ := by
        apply (div_eq_div_iff hsr₀ (mul_ne_zero hsr₀ hsum)).mpr
        calc
          _ = (2 * (s * r)) * ((r - s) * (r + s)) := by ring
          _ = _ := by rw [hrs, mul_one]
  change 1 / ((x + 1) * r) ≤ 2 * (1 / s - 1 / r)
  rw [hid]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hm : s * r ≤ r ^ 2 := by nlinarith
  nlinarith [mul_nonneg hr.le (show 0 ≤ 2 * r ^ 2 - (s * r + s ^ 2) by nlinarith)]

theorem sum_inv_mul_sqrt_shift_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    (∑ k ∈ range K, 1 / (((k + (N + 1) : ℕ) : ℝ) * Real.sqrt (k + (N + 1) : ℕ))) ≤
      2 * (1 / Real.sqrt N - 1 / Real.sqrt (K + N : ℕ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hstep := inv_mul_sqrt_step (show (0 : ℝ) < (K + N : ℕ) by exact_mod_cast (show 0 < K + N by omega))
    have heq : ((K + (N + 1) : ℕ) : ℝ) = (K + N : ℕ) + 1 := by push_cast; ring
    have heq' : ((K + 1 + N : ℕ) : ℝ) = (K + N : ℕ) + 1 := by push_cast; ring
    rw [heq]
    rw [heq']
    linarith

theorem summable_inv_mul_sqrt :
    Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.sqrt n)) := by
  have h := summable_inv_nat_mul_sqrt.mul_left (1 / 16 : ℝ)
  convert h using 1
  funext n
  ring

theorem inv_mul_sqrt_tail_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, 1 / (((k + (N + 1) : ℕ) : ℝ) * Real.sqrt (k + (N + 1) : ℕ))) ≤
      2 / Real.sqrt N := by
  have hs := summable_inv_mul_sqrt.comp_injective
    (i := fun k : ℕ => k + (N + 1)) (fun _ _ h => Nat.add_right_cancel h)
  apply hs.tsum_le_of_sum_range_le
  intro K
  dsimp only [Function.comp_def]
  have h := sum_inv_mul_sqrt_shift_le hN K
  calc
    _ ≤ 2 * (1 / Real.sqrt N - 1 / Real.sqrt (K + N : ℕ)) := h
    _ ≤ 2 * (1 / Real.sqrt N) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)
    _ = _ := by ring

end BrunTitchmarsh
