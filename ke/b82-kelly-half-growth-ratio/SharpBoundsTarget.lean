/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ke/b82-kelly-half-growth-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Continuous-time Half-Kelly growth retention ratio `(μ*(f/2) - (1/2)*σ²*(f/2)²) / (μ*f - (1/2)*σ²*f²) = 3/4 ≥ C` where `f = μ/σ²`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ μ σ : ℝ, 0 < μ → 0 < σ →
    let f := μ / σ ^ 2
    C ≤ (μ * (f / 2) - (1 / 2) * σ ^ 2 * (f / 2) ^ 2) / (μ * f - (1 / 2) * σ ^ 2 * f ^ 2)

theorem target_bound : target_pred (3/4) := by
  intro μ σ hμ hσ
  dsimp only
  have hden : μ * (μ / σ^2) - (1/2:ℝ) * σ^2 * (μ/σ^2)^2 = μ^2/(2*σ^2) := by
    field_simp [hσ.ne']
    ring
  rw [hden]
  apply le_of_eq
  have hd : 0 < μ^2/(2*σ^2) := by positivity
  field_simp [hσ.ne',hμ.ne',hd.ne']
  ring

#print axioms target_bound

end SharpBounds
