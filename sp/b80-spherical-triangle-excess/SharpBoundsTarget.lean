import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sp/b80-spherical-triangle-excess/ (exclude .lake/) -/


namespace SharpBounds

/-- Girard spherical triangle area ceiling for angles in `(0, π)`: `α + β + γ - π ≤ C` (`2π`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ α β γ : ℝ, α < Real.pi → β < Real.pi → γ < Real.pi → α + β + γ - Real.pi ≤ C

theorem target_bound : target_pred (6.28318530717958647694) := by
  intro α β γ hα hβ hγ
  linarith only [hα,hβ,hγ,Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
