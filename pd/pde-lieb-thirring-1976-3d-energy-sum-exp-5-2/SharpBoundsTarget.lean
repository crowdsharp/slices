import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.pde_lieb_thirring_3d_5_2_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : pde_lieb_thirring_3d_5_2_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pd/pde-lieb-thirring-1976-3d-energy-sum-exp-5-2/ (exclude .lake/) -/


/-!
# Lieb–Thirring (PRL 1975 / 1976) 3D Fermionic Bound-State Eigenvalue-Sum Potential Exponent (1 + 3/2 = 5/2)
CrowdSharp constant `pde-lieb-thirring-1976-3d-energy-sum-exp-5-2` (Mathematical Physics & Spectral PDEs).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `pde-lieb-thirring-1976-3d-energy-sum-exp-5-2`: Elliott Lieb & Walter Thirring (Phys. Rev. Lett. 35, 1975; Studies in Math. Phys. 1976, Abel/Gauss/Kyoto honors) proved their kinetic-energy / eigenvalue-sum inequality with exact semiclassical Weyl exponent 1 + 3/2 = 5/2 in 3D, giving a sleek 4-page proof of Dyson–Lenard Stability of Matter (while determining whether L_{1,3} equals its semiclassical constant L^{cl}_{1,3} = 1/(15π²) remains a famous open conjecture)! -/
def pde_lieb_thirring_3d_5_2_prop (C : ℝ) : Prop :=
  C = (5 : ℝ) / 2

theorem target_bound : pde_lieb_thirring_3d_5_2_prop (5/2) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
