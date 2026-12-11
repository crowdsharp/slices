import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Uniform 1-Line Triangle Bound |ζ(σ + it)| ≤ ζ(2) ≤ C Across All σ ≥ 2 and t ∈ ℝ (`sup_{sigma >= 2, t in R} |zeta(sigma + i*t)| <= sum_{n>=1} 1/n^2 <= C  (pi^2/6 = 1.644934...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ((Finset.Icc 1 N).sum (fun n => (1 : ℝ) / (n : ℝ) ^ 2)) ≤ C ∧ Real.pi ^ 2 / 6 ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1644934066848226437/1000000000000000000 : ℝ) := by
  have hc := mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (show 0 ≤ Real.pi by positivity)
  have hc' := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (show (0 : ℝ) ≤ 3.14159265358979323847 by norm_num)
  have hpi : Real.pi ^ 2 / 6 ≤ 1644934066848226437/1000000000000000000 := by nlinarith only [hc,hc']
  intro N _
  refine ⟨?_,hpi⟩
  have h := hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 N) (fun i _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq] at h
  exact h.trans hpi
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
