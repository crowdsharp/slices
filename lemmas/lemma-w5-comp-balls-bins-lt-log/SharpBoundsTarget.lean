import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Balls-into-Bins Load Strictly Sub-Logarithmic for n ≥ 16: ln n / ln ln n < ln n. -/
noncomputable def lemma_w5_comp_balls_bins_lt_log_spec : Prop :=
  ∀ n : ℕ, 16 ≤ n → Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ)

theorem target_lemma : lemma_w5_comp_balls_bins_lt_log_spec := by
  unfold lemma_w5_comp_balls_bins_lt_log_spec
  intro n hn
  have hr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  have hex : Real.exp 1 < Real.log 16 := by
    rw [h16]
    linarith only [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have hn' := hex.trans_le (Real.log_le_log (by norm_num) hr)
  have hll := Real.log_lt_log (Real.exp_pos 1) hn'
  rw [Real.log_exp] at hll
  have hp : 0 < Real.log (n : ℝ) := (Real.exp_pos 1).trans hn'
  have hl : 0 < Real.log (Real.log (n : ℝ)) := (by norm_num : (0 : ℝ) < 1).trans hll
  exact (div_lt_iff₀ hl).2 (by simpa only [mul_one] using (mul_lt_mul_of_pos_left hll hp))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
