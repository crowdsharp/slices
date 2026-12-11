import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.pde_killip_visan_kdv_m1_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : pde_killip_visan_kdv_m1_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pd/pde-killip-visan-2019-kdv-sharp-sobolev-minus-1/ (exclude .lake/) -/


/-!
# Killip–Vişan (Ann. of Math. 2019) & Kappeler–Topalov (2006) Sharp KdV Global Well-Posedness Sobolev Floor (s = −1)
CrowdSharp constant `pde-killip-visan-2019-kdv-sharp-sobolev-minus-1` (Dispersive & Integrable PDEs).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `pde-killip-visan-2019-kdv-sharp-sobolev-minus-1`: Thomas Kappeler & Peter Topalov (Duke Math. J. 2006, on 𝕋 via Birkhoff coordinates) and Rowan Killip & Monica Vişan (Ann. of Math. 190, 2019, on BOTH ℝ and 𝕋 via commuting trace-log Perturbation Determinant flows!) proved global well-posedness of KdV all the way down to H^{−1}—which is COMPLETELY SHARP because Molinet (2011–12) proved KdV is ill-posed in H^s for EVERY s < −1! -/
def pde_killip_visan_kdv_m1_prop (C : ℝ) : Prop :=
  C = -1

theorem target_bound : pde_killip_visan_kdv_m1_prop (-1) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
