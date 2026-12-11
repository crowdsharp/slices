/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b32-catalan-no-consecutive-cubes/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Lower bound `C` (`C = 7` exact, attained at `2³ - 1³ = 7`) on `x³ - y³` for positive integers `x > y ≥ 1`. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ x y : ℕ, 1 ≤ y → y < x → C ≤ ((x ^ 3 - y ^ 3 : ℕ) : ℝ)

theorem target_bound : target_pred 7 := by
  refine ⟨by norm_num,?_⟩
  intro x y hy hxy
  have hstep : (y+1)^3 ≤ x^3 := Nat.pow_le_pow_left (by omega) _
  have hmin : 7 + y^3 ≤ (y+1)^3 := by
    have hsq : 1 ≤ y^2 := by simpa using Nat.pow_le_pow_left hy 2
    nlinarith
  have hn : 7 ≤ x^3 - y^3 := by omega
  exact_mod_cast hn

theorem coefficient_ceiling (C : ℝ) (h : target_pred C) : C ≤ 7 := by
  simpa using h.2 2 1 (by decide) (by decide)

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
