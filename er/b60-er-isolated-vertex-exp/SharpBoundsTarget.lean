import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Isolated vertex probability at `p = (log n)/n`: `(1 - log n / n)^(n-1) ≤ C / n` for all `n ≥ 3` (`C = 3/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    (1 - Real.log (n : ℝ) / (n : ℝ)) ^ (n - 1) ≤ C / (n : ℝ)

private theorem log_one_sub_upper {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) :
    Real.log (1 - y) ≤ -y - y ^ 2 / 2 := by
  have hden : 0 < 1 - y := sub_pos.mpr hy1
  have hden' : 0 < 2 - y := by linarith
  have hdiv : 0 ≤ y / (1 - y) := div_nonneg hy hden.le
  have hsum : 0 < y / (1 - y) + 2 := by linarith
  have h := Real.le_log_one_add_of_nonneg hdiv
  have hinv : 1 + y / (1 - y) = (1 - y)⁻¹ := by
    field_simp
    ring
  have hratio : 2 * (y / (1 - y)) / (y / (1 - y) + 2) = 2 * y / (2 - y) := by
    field_simp
    ring
  rw [hinv, Real.log_inv, hratio] at h
  have hquad : y + y ^ 2 / 2 ≤ 2 * y / (2 - y) := by
    apply (le_div_iff₀ hden').2
    nlinarith only [pow_nonneg hy 3]
  linarith only [h, hquad]

private theorem exp_one_sixth_le : Real.exp (1 / 6 : ℝ) ≤ (6 / 5 : ℝ) := by
  have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)
  rw [show (1 + 1 / 5 : ℝ) = 6 / 5 by norm_num] at h
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 6 / 5)]
  apply Real.exp_le_exp.mpr
  norm_num at h
  linarith

private theorem isolated_vertex_tail (n : ℕ) (hn : 4 ≤ n) :
    (1 - Real.log (n : ℝ) / (n : ℝ)) ^ (n - 1) ≤ (6 / 5 : ℝ) / (n : ℝ) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hone : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let y : ℝ := Real.log (n : ℝ) / (n : ℝ)
  have hy : 0 ≤ y := div_nonneg (Real.log_nonneg hone) hn₀.le
  have hy1 : y < 1 := by
    apply (div_lt_one hn₀).2
    linarith only [Real.log_le_sub_one_of_pos hn₀]
  have hbase : 0 < 1 - y := sub_pos.mpr hy1
  have hexp : 1 - y ≤ Real.exp (-y - y ^ 2 / 2) := by
    rw [← Real.exp_log hbase]
    exact Real.exp_le_exp.mpr (log_one_sub_upper hy hy1)
  have hcast : (↑(n - 1) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hsteps : (3 : ℝ) ≤ (↑(n - 1) : ℝ) := by
    exact_mod_cast (show 3 ≤ n - 1 by omega)
  have hmul := mul_le_mul_of_nonneg_right hsteps (by positivity : 0 ≤ y ^ 2 / 2)
  have hylog : (n : ℝ) * y = Real.log (n : ℝ) := by
    dsimp [y]
    field_simp
  calc
    (1 - y) ^ (n - 1) ≤ Real.exp (-y - y ^ 2 / 2) ^ (n - 1) :=
      pow_le_pow_left₀ hbase.le hexp _
    _ = Real.exp ((↑(n - 1) : ℝ) * (-y - y ^ 2 / 2)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp ((1 / 6 : ℝ) - Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [hcast] at hmul ⊢
      nlinarith only [hmul, hylog, sq_nonneg (3 * y - 1)]
    _ = Real.exp (1 / 6 : ℝ) / (n : ℝ) := by rw [Real.exp_sub, Real.exp_log hn₀]
    _ ≤ (6 / 5 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right exp_one_sixth_le hn₀.le

theorem target_bound : target_pred (12050917434 / 10000000000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  by_cases h3 : n = 3
  · subst n
    change (1 - Real.log 3 / 3) ^ 2 ≤ (12050917434 / 10000000000 : ℝ) / 3
    have hx : 0 ≤ 1 - Real.log 3 / 3 := by linarith only [Real.log_three_lt_d9]
    have hle : 1 - Real.log 3 / 3 ≤ (1 - 1.0986122885 / 3 : ℝ) := by
      linarith only [Real.log_three_gt_d9]
    exact (pow_le_pow_left₀ hx hle 2).trans (by norm_num)
  · have hn4 : 4 ≤ n := by omega
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (isolated_vertex_tail n hn4).trans (div_le_div_of_nonneg_right (by norm_num) hn0)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
