/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-catalan-growth-base-four/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Asymptotic Exponential Growth Base of Catalan Numbers (C_{n+1} / C_n → C = 4) (`w7-catalan-growth-base-four`):
    Catalan consecutive ratios 2(2n+1)/(n+2) increase monotonically to the exact limit C = 4. -/
def target_pred (C : ℝ) : Prop :=
  (4 : ℝ) ≤ C ∧ ∀ (n : ℕ), (2 * (2 * (n : ℝ) + 1)) / ((n : ℝ) + 2) ≤ C

theorem target_bound : target_pred (4) := by
  refine ⟨le_rfl, fun n => (div_le_iff₀ (by positivity)).2 ?_⟩
  linarith

end SharpBounds

#print axioms SharpBounds.target_bound
