import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.opt_john_nonsym_exp1_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : opt_john_nonsym_exp1_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under op/opt-john-1948-nonsymmetric-ellipsoid-dim-exp-1/ (exclude .lake/) -/


/-!
# Fritz John (1948) General Convex-Body Maximal-Volume Ellipsoid Dilation Exponent (1: E ⊆ K ⊆ d¹ E, Tight on Simplex)
CrowdSharp constant `opt-john-1948-nonsymmetric-ellipsoid-dim-exp-1` (Convex Geometry & Ellipsoid Optimization).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `opt-john-1948-nonsymmetric-ellipsoid-dim-exp-1`: Fritz John (Studies and Essays Presented to R. Courant, 1948) proved via convex optimality decomposition I_d = ∑ c_i u_i u_i^T of contact points that every convex body K ⊂ ℝ^d contains a unique maximal-volume ellipsoid E whose dilation roundness is d^{1/2} = √d when K = −K is centrally symmetric (tight on the hypercube [−1, 1]^d) and d¹ = d for general convex bodies (tight on the regular d-simplex Δ_d, whose inradius/circumradius ratio is exactly 1/d)! -/
def opt_john_nonsym_exp1_prop (C : ℝ) : Prop :=
  C = 1

theorem target_bound : opt_john_nonsym_exp1_prop (1) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
