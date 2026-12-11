import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under di/b83-dido-semicircle-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Dido's semicircle area-to-length-squared ratio for `r > 0`: `((1/2)*π*r^2) / (π*r)^2 = 1/(2π) ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → C ≤ ((1 / 2) * Real.pi * r ^ 2) / (Real.pi * r) ^ 2

theorem target_bound : target_pred (159154943091895/1000000000000000) := by
  intro r hr
  have he : ((1/2 : ℝ) * Real.pi * r^2) / (Real.pi*r)^2 = 1/(2*Real.pi) := by
    field_simp [Real.pi_ne_zero, hr.ne']
    <;> ring
  rw [he, le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
  linarith [Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
