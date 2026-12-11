import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Le Cam's Poisson-Binomial L1 inequality at `n = 1`: `|(1-p) - exp(-p)| + |p - p*exp(-p)| + (1 - (1+p)*exp(-p)) ≤ C * p^2` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    |(1 - p) - Real.exp (-p)| + |p - p * Real.exp (-p)| + (1 - (1 + p) * Real.exp (-p)) ≤ C * p ^ 2

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro p hp _
  have hfirst : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hsecond : p * Real.exp (-p) ≤ p :=
    mul_le_of_le_one_right hp (by simpa using Real.exp_le_exp.2 (show -p ≤ 0 by linarith))
  have hthird : (1+p) * Real.exp (-p) ≤ 1 := by
    calc
      _ ≤ Real.exp p * Real.exp (-p) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp p])
        (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [abs_of_nonpos (sub_nonpos.mpr hfirst), abs_of_nonneg (sub_nonneg.mpr hsecond)]
  have bound := mul_le_mul_of_nonneg_left (show 1-Real.exp (-p) ≤ p by linarith) (show 0 ≤ 2*p by linarith)
  nlinarith only [bound]

end SharpBounds

#print axioms SharpBounds.target_bound
