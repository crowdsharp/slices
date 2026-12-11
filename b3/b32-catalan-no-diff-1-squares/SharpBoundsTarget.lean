/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b32-catalan-no-diff-1-squares/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Lower bound `C` (`C = 3` exact, attained at `2² - 1² = 3`) on `x² - y²` for positive integers `x > y ≥ 1`. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ x y : ℕ, 1 ≤ y → y < x → C ≤ ((x ^ 2 - y ^ 2 : ℕ) : ℝ)

theorem target_bound : target_pred 3 := by
  refine ⟨by norm_num,?_⟩
  intro x y hy hxy
  have hstep : (y+1)^2 ≤ x^2 := Nat.pow_le_pow_left (by omega) _
  have hmin : 3 + y^2 ≤ (y+1)^2 := by
    nlinarith
  have hn : 3 ≤ x^2 - y^2 := by omega
  exact_mod_cast hn

theorem coefficient_ceiling (C : ℝ) (h : target_pred C) : C ≤ 3 := by
  simpa using h.2 2 1 (by decide) (by decide)

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
