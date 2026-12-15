import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-randomized-ski-rental-k2-fee-9` — Online Algorithms · Randomized Competitive Analysis):
    Randomized Online Ski-Rental Competitive Ratio (Buy Horizon K = 2, Mobilization Fee m = 9).
    Exact Karlin–Manasse–McGeoch–Owicki randomized online competitive ratio (2+9)·2^1/((2+9)·2^1 − 1^2) = 22/21 (< e/(e−1)), strictly beating the optimal deterministic break-even ratio (2K+m−1)/(K+m) = 12/11. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ p : Fin 2 → ℝ,
    (∀ k : Fin 2, 0 ≤ p k) ∧ (∑ k : Fin 2, p k) = 1 ∧
    ∀ t : Fin 2,
      (∑ k : Fin 2, (if k.1 ≤ t.1 then (((k.1 + 11 : ℕ) : ℝ)) else (((t.1 + 10 : ℕ) : ℝ))) * p k) ≤
        C * (((t.1 + 10 : ℕ) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (22/21 : ℝ) := by
  let p : Fin 2 → ℝ := ![10/21, 11/21]
  refine ⟨by norm_num, p, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [p]
  · norm_num [Fin.sum_univ_succ, p]
  · intro t
    fin_cases t <;> norm_num [Fin.sum_univ_succ, Fin.val_succ, p]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (22/21 : ℝ) ≤ C := by
  obtain ⟨_, p, _, hmass, ht⟩ := h
  have ht0 := ht (0 : Fin 2)
  have ht1 := ht (1 : Fin 2)
  norm_num [Fin.sum_univ_succ, Fin.val_succ] at hmass ht0 ht1
  linarith only [hmass, ht0, ht1]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
