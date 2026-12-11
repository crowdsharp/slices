import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.pde_kenig_merle_nls5_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : pde_kenig_merle_nls5_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pd/pde-kenig-merle-2006-3d-energy-critical-nls-5/ (exclude .lake/) -/


/-!
# Kenig–Merle (Invent. Math. 2006) & Colliander–Keel–Staffilani–Takaoka–Tao (Ann. Math. 2008) 3D Energy-Critical NLS Power (5)
CrowdSharp constant `pde-kenig-merle-2006-3d-energy-critical-nls-5` (Dispersive PDEs).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `pde-kenig-merle-2006-3d-energy-critical-nls-5`: Jean Bourgain (JAMS 1999, radial) and Colliander–Keel–Staffilani–Takaoka–Tao ('I-team', Ann. of Math. 167, 2008, general defocusing!) proved global well-posedness and scattering for ALL defocusing quintic 3D NLS data, while Carlos Kenig & Frank Merle (Invent. Math. 166, 2006) created the Concentration-Compactness + Rigidity roadmap classifying focusing scattering vs. blowup below the Aubin–Talenti ground state W! -/
def pde_kenig_merle_nls5_prop (C : ℝ) : Prop :=
  C = 5

theorem target_bound : pde_kenig_merle_nls5_prop (5) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
