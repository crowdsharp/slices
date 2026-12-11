/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-sophie-germain-composite-threshold/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Compositeness Threshold for n⁴ + 4 (Composite for All n ≥ C = 2) (`w6-sophie-germain-composite-threshold`):
    Exact threshold n₀ = 2 above which n⁴ + 4 is always composite by Sophie Germain's identity. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (2 : ℝ) ≤ C ∧ ∀ n : ℤ, (C ≤ (n : ℝ)) → 2 ≤ n → 2 ≤ n ^ 2 - 2 * n + 2

private theorem factor_lower (n : ℤ) (hn : 2 ≤ n) : 2 ≤ n ^ 2 - 2 * n + 2 := by
  have h : 0 ≤ n * (n - 2) := mul_nonneg (by omega) (by omega)
  nlinarith only [h]

theorem target_bound : target_pred 2 := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  intro n _ hn
  exact factor_lower n hn

#print axioms target_bound

end SharpBounds
