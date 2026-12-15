import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-randomized-ski-rental-k3-fee-8` — Online Algorithms · Randomized Competitive Analysis):
    Randomized Online Ski-Rental Competitive Ratio (Buy Horizon K = 3, Mobilization Fee m = 8).
    Exact Karlin–Manasse–McGeoch–Owicki randomized online competitive ratio (3+8)·3^2/((3+8)·3^2 − 2^3) = 99/91 (< e/(e−1)), strictly beating the optimal deterministic break-even ratio (2K+m−1)/(K+m) = 13/11. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ p : Fin 3 → ℝ,
    (∀ k : Fin 3, 0 ≤ p k) ∧ (∑ k : Fin 3, p k) = 1 ∧
    ∀ t : Fin 3,
      (∑ k : Fin 3, (if k.1 ≤ t.1 then (((k.1 + 11 : ℕ) : ℝ)) else (((t.1 + 9 : ℕ) : ℝ))) * p k) ≤
        C * (((t.1 + 9 : ℕ) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (99/91 : ℝ) := by
  let p : Fin 3 → ℝ := ![36/91, 22/91, 33/91]
  refine ⟨by norm_num, p, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [p]
  · norm_num [Fin.sum_univ_succ, p]
  · intro t
    fin_cases t <;> norm_num [Fin.sum_univ_succ, Fin.val_succ, p]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (99/91 : ℝ) ≤ C := by
  obtain ⟨_, p, _, hmass, ht⟩ := h
  have ht0 := ht (0 : Fin 3)
  have ht1 := ht (1 : Fin 3)
  have ht2 := ht (2 : Fin 3)
  norm_num [Fin.sum_univ_succ, Fin.val_succ] at hmass ht0 ht1 ht2
  linarith only [hmass, ht0, ht1, ht2]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
