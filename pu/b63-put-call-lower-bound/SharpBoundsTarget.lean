/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pu/b63-put-call-lower-bound/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Merton no-arbitrage European call lower bound from put-call parity (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ S K r T call put : ℝ, 0 ≤ put → 0 ≤ call →
    call - put = S - K * Real.exp (-r * T) →
    C * max (S - K * Real.exp (-r * T)) 0 ≤ call

theorem target_bound : target_pred (1) := by
  intro S K r T call put hp hc h
  rw [one_mul]
  exact max_le (by linarith only [h,hp]) hc

#print axioms target_bound

end SharpBounds
