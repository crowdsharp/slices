import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Isolated vertex probability at `p = (log n)/n`: `(1 - log n / n)^(n-1) ≤ C / n` for all `n ≥ 3` (`C = 3/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    (1 - Real.log (n : ℝ) / (n : ℝ)) ^ (n - 1) ≤ C / (n : ℝ)

end SharpBounds

namespace SharpBounds

private theorem power_cover (n : ℕ) (hn : 3 ≤ n) : (n:ℝ) ≤ (14423/10000 : ℝ)^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=2
    · subst n
      norm_num
    · have hn' : 3 ≤ n := by omega
      have hr : (3:ℝ) ≤ n := by exact_mod_cast hn'
      have hx := mul_le_mul_of_nonneg_right (ih hn') (by norm_num : 0 ≤ (14423/10000 : ℝ))
      rw [pow_succ, Nat.cast_succ]
      linarith only [hr, hx]

theorem target_bound : target_pred (14423/10000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let y : ℝ := Real.log (n:ℝ) / n
  have hbase : 0 ≤ 1-y := by
    have hlog := Real.log_le_sub_one_of_pos hn₀
    exact sub_nonneg.mpr ((div_le_one hn₀).2 (by linarith))
  have h : 1-y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hlog := Real.log_le_log hn₀ (power_cover n hn)
  rw [Real.log_pow] at hlog
  have hy : y ≤ Real.log (14423/10000 : ℝ) := by
    exact (div_le_iff₀ hn₀).2 (by simpa [mul_comm] using hlog)
  have hexp : Real.exp y ≤ (14423/10000 : ℝ) := by
    apply (Real.exp_le_exp.2 hy).trans
    rw [Real.exp_log (by norm_num)]
  calc
    _ ≤ Real.exp (-y)^(n-1) := pow_le_pow_left₀ hbase h _
    _ = Real.exp y / (n:ℝ) := by
      rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_log hn₀, ← Real.exp_neg,
        ← Real.exp_add]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      dsimp [y]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hexp hn₀.le

end SharpBounds

#print axioms SharpBounds.target_bound
