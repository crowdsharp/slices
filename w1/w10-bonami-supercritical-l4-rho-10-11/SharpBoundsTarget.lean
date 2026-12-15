import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-bonami-supercritical-l4-rho-10-11/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-bonami-supercritical-l4-rho-10-11` — Discrete Harmonic Analysis · Supercritical Hypercontractivity):
    Bonami–Beckner Supercritical Two-Point L²→L⁴ Noise Ratio at ρ = 10/11.
    Exact boolean two-point fourth-moment inflation factor 8ρ⁴/(6ρ²−1−ρ⁴) = 80000/47959 at correlation ρ = 10/11 > 1/√3, interpolating between Bonami's threshold 1 and Clarkson's ρ=1 constant 2. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ,
    ((a + ((10 : ℝ) / (11 : ℝ)) * b) ^ 4 + (a - ((10 : ℝ) / (11 : ℝ)) * b) ^ 4) / 2 ≤ C * (a ^ 2 + b ^ 2) ^ 2

theorem target_bound : target_pred (80000/47959) := by
  refine ⟨by norm_num, ?_⟩
  intro a b
  nlinarith only [sq_nonneg ((21659/47959 : ℝ)*a^2 - (26300/47959 : ℝ)*b^2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
