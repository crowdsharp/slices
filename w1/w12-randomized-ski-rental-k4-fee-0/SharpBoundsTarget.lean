import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-randomized-ski-rental-k4-fee-0` — Online Algorithms · Randomized Competitive Analysis):
    Randomized Online Ski-Rental Competitive Ratio (Buy Horizon K = 4, Mobilization Fee m = 0).
    Exact Karlin–Manasse–McGeoch–Owicki randomized online competitive ratio (4+0)·4^3/((4+0)·4^3 − 3^4) = 256/175 (< e/(e−1)), strictly beating the optimal deterministic break-even ratio (2K+m−1)/(K+m) = 7/4. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ p : Fin 4 → ℝ,
    (∀ k : Fin 4, 0 ≤ p k) ∧ (∑ k : Fin 4, p k) = 1 ∧
    ∀ t : Fin 4,
      (∑ k : Fin 4, (if k.1 ≤ t.1 then (((k.1 + 4 : ℕ) : ℝ)) else (((t.1 + 1 : ℕ) : ℝ))) * p k) ≤
        C * (((t.1 + 1 : ℕ) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (256/175 : ℝ) := by
  let p : Fin 4 → ℝ := ![27/175, 36/175, 48/175, 64/175]
  refine ⟨by norm_num, p, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [p]
  · norm_num [Fin.sum_univ_succ, p]
  · intro t
    fin_cases t <;> norm_num [Fin.sum_univ_succ, Fin.val_succ, p]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (256/175 : ℝ) ≤ C := by
  obtain ⟨_, p, _, hmass, ht⟩ := h
  have ht0 := ht (0 : Fin 4)
  have ht1 := ht (1 : Fin 4)
  have ht2 := ht (2 : Fin 4)
  have ht3 := ht (3 : Fin 4)
  norm_num [Fin.sum_univ_succ, Fin.val_succ] at hmass ht0 ht1 ht2 ht3
  linarith only [hmass, ht0, ht1, ht2, ht3]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
