import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fr/b74-frobenius-spectral-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Rank-2 Frobenius-to-spectral norm squared ratio: `s1^2 + s2^2 ≤ C * (max s1 s2)^2` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ → s₁ ^ 2 + s₂ ^ 2 ≤ C * (max s₁ s₂) ^ 2

theorem target_bound : target_pred (2) := by
  intro a b ha hb
  have h₁ := (sq_le_sq₀ ha (ha.trans (le_max_left a b))).2 (le_max_left a b)
  have h₂ := (sq_le_sq₀ hb (hb.trans (le_max_right a b))).2 (le_max_right a b)
  linarith only [h₁,h₂]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
