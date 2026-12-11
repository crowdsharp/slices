import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MovingSofaTwoAngleEnvelopeCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MovingSofaTwoAngleEnvelopeCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/moving-sofa-two-angle-envelope-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Moser–Hammersley 45-Degree Right-Triangle Corridor Envelope Area Ceiling (A ≤ C) (`moving-sofa-two-angle-envelope-cap`):
    Rational upper bound C >= 2 * sqrt 2 certifying Hammersley's 3-frame corridor area cap. -/
def MovingSofaTwoAngleEnvelopeCapBound (C : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ^ 2 ≤ 8 → u ≤ C

theorem target_bound : MovingSofaTwoAngleEnvelopeCapBound (2.8284271248) := by
  intro u hu hu2
  by_contra! h
  have hgreater := mul_self_lt_mul_self (show (0:ℝ) ≤ 2.8284271248 by norm_num) h
  have hsq : (8:ℝ) < 2.8284271248 * 2.8284271248 := by norm_num
  exact (not_lt_of_ge (by simpa only [pow_two] using hu2)) (hsq.trans hgreater)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
