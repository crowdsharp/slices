/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-euler-powers-elkies-k4/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: explicit positive integer counterexample `a⁴ + b⁴ + c⁴ = d⁴`
    with `d ≤ C` (Frye's minimal counterexample has `C = 422481`). -/
def B23EulerPowersElkiesK4Bound (C : ℝ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a ^ 4 + b ^ 4 + c ^ 4 = d ^ 4 ∧ (d : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23EulerPowersElkiesK4Bound (422481 : ℝ) := by
  refine ⟨95800, 217519, 414560, 422481, ?_⟩ <;> norm_num

#print axioms SharpBounds.target_bound
