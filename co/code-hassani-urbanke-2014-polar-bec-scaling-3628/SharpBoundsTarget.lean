import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.code_polar_bec_scaling_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : code_polar_bec_scaling_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/code-hassani-urbanke-2014-polar-bec-scaling-3628/ (exclude .lake/) -/


/-!
# Hassani–Alishahi–Urbanke (IEEE TIT 2014) Arıkan Polar Code BEC Scaling-Exponent Upper Enclosure (3.628)
CrowdSharp constant `code-hassani-urbanke-2014-polar-bec-scaling-3628` (Coding & Information Theory).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `code-hassani-urbanke-2014-polar-bec-scaling-3628`: S. Hamed Hassani, Kasra Alishahi & Rüdiger Urbanke (IEEE TIT 2014) proved that Arıkan's 2×2 polar codes approach BEC capacity with polynomial blocklength scaling N ~ (I(W) − R)^{−μ} where μ ≈ 3.627 ≤ 3.628, while Fazeli, Hassani, Mondelli & Vardy (IEEE TIT 2021) proved large ℓ × ℓ polarization kernels drive μ_ℓ → 2 (the optimal PPV dispersion limit)! -/
def code_polar_bec_scaling_prop (C : ℝ) : Prop :=
  2 ≤ C ∧ C ≤ (3628 : ℝ) / 1000

theorem target_bound : code_polar_bec_scaling_prop (2) := by
  constructor <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
