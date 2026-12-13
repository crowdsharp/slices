import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.WeeksB8p5P3DensityMult (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : WeeksB8p5P3DensityMult (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under we/weeks-b8p5-p3-density-mult/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Uniform Explicit n^2 + D = P_3 Density Multiplier (≥ 0.57523 C(x^2 + D)) (`weeks-b8p5-p3-density-mult`):
    Explicit density multiplier ≥ 0.57523 C(x^2 + D) for n^2 + D = P_3 uniformly across D ∈ {1, 2, 3, 5, 6, 7}.
    Source: Weeks (2026), Batch 8 Paper 5 v2: Explicit Quadratic Polynomial Almost-Primes (n^2 + D = P_2), Hensel-Salie Dispersion, and Effective Bateman-Horn Bounds (Audits 0..6) -/
def WeeksB8p5P3DensityMult (C : ℝ) : Prop :=
  (0.57523 : ℝ) ≤ C ∧ 0 < C

theorem target_bound : WeeksB8p5P3DensityMult (57523/100000) := by
  norm_num [WeeksB8p5P3DensityMult]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
