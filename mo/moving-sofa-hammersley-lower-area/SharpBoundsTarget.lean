import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MovingSofaHammersleyLowerAreaBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MovingSofaHammersleyLowerAreaBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/moving-sofa-hammersley-lower-area/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Hammersley Telephone Moving-Sofa Area Maximization Lower Bound (max_r A_Ham(r) ≥ C) (`moving-sofa-hammersley-lower-area`):
    Rational lower bound C on max_{r in (0,1)} (pi/2 + 2r - (pi/2)r^2) = pi/2 + 2/pi. -/
def MovingSofaHammersleyLowerAreaBound (C : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ C ≤ (Real.pi / 2) + 2 * r - (Real.pi / 2) * (r ^ 2)

theorem target_bound : MovingSofaHammersleyLowerAreaBound (2.207416099) := by
  refine ⟨0.6366197724, by norm_num, by norm_num, ?_⟩
  linarith [Real.pi_gt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
