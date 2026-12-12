import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under hy/b80-hyperbolic-triangle-area/ (exclude .lake/) -/


namespace SharpBounds

/-- Gauss–Bonnet hyperbolic triangle area ceiling: `α, β, γ > 0 → π - (α + β + γ) ≤ C` (`π`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → Real.pi - (α + β + γ) ≤ C

theorem target_bound : target_pred (3.14159265358979323847) := by
  intro α β γ hα hβ hγ
  linarith only [hα,hβ,hγ,Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
