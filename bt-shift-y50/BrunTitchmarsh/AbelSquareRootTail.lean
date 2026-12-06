import BrunTitchmarsh.ThreeHalvesTail

/-! The summable weight arising in partial summation of a square-root error. -/
namespace BrunTitchmarsh
open Finset

noncomputable def abelSqrtWeight (n : ℕ) : ℝ := 1 / (Real.sqrt n * ((n : ℝ) + 1))

theorem abelSqrtWeight_nonneg (n : ℕ) : 0 ≤ abelSqrtWeight n := by
  unfold abelSqrtWeight
  positivity

theorem abelSqrtWeight_le (n : ℕ) : abelSqrtWeight n ≤ 1 / ((n : ℝ) * Real.sqrt n) := by
  by_cases hn : n = 0
  · simp [hn, abelSqrtWeight]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold abelSqrtWeight
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

theorem abelSqrtWeight_summable : Summable abelSqrtWeight :=
  Summable.of_nonneg_of_le abelSqrtWeight_nonneg abelSqrtWeight_le summable_inv_mul_sqrt

theorem abelSqrtWeight_step {n : ℕ} (hn : 1 ≤ n) :
    abelSqrtWeight n ≤ 2 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) := by
  let s := Real.sqrt (n : ℝ)
  let r := Real.sqrt (n + 1 : ℕ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < s := Real.sqrt_pos.mpr hn0
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hr2 : r ^ 2 = (n : ℝ) + 1 := by simpa [r] using Real.sq_sqrt (Nat.cast_nonneg (n + 1))
  have hsr : s ≤ r := Real.sqrt_le_sqrt (by norm_num)
  have hrs : (r - s) * (r + s) = 1 := by nlinarith
  have hid : 2 * (1 / s - 1 / r) = 2 / (s * r * (r + s)) := by
    have hsr₀ : s * r ≠ 0 := mul_ne_zero hs.ne' hr.ne'
    have hsum : r + s ≠ 0 := (add_pos hr hs).ne'
    calc
      _ = (2 * (r - s)) / (s * r) := by field_simp [hs.ne', hr.ne'] <;> ring
      _ = _ := by
        apply (div_eq_div_iff hsr₀ (mul_ne_zero hsr₀ hsum)).mpr
        calc
          _ = (2 * (s * r)) * ((r - s) * (r + s)) := by ring
          _ = _ := by rw [hrs, mul_one]
  change 1 / (s * ((n : ℝ) + 1)) ≤ 2 * (1 / s - 1 / r)
  rw [hid, ← hr2]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (mul_pos hs hr).le (sub_nonneg.mpr hsr)]

theorem sum_abelSqrtWeight_shift {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    (∑ k ∈ range K, abelSqrtWeight (k + N)) ≤
      2 * (1 / Real.sqrt N - 1 / Real.sqrt (K + N : ℕ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hstep := abelSqrtWeight_step (by omega : 1 ≤ K + N)
    rw [show K + 1 + N = K + N + 1 by omega]
    linarith

theorem abelSqrtWeight_tail {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, abelSqrtWeight (k + N)) ≤ 2 / Real.sqrt N := by
  have hs := abelSqrtWeight_summable.comp_injective
    (i := fun k : ℕ => k + N) (fun _ _ h => Nat.add_right_cancel h)
  apply hs.tsum_le_of_sum_range_le
  intro K
  calc
    _ ≤ 2 * (1 / Real.sqrt N - 1 / Real.sqrt (K + N : ℕ)) := sum_abelSqrtWeight_shift hN K
    _ ≤ 2 * (1 / Real.sqrt N) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)
    _ = _ := by ring

end BrunTitchmarsh
