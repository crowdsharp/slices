import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.pde_strichartz_3d_10_3_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : pde_strichartz_3d_10_3_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pd/pde-strichartz-keel-tao-3d-schrodinger-10-3/ (exclude .lake/) -/


/-!
# Strichartz (1977) & Keel–Tao (AJM 1998) 3D Schrödinger Symmetric Space-Time Dispersive Exponent (10/3)
CrowdSharp constant `pde-strichartz-keel-tao-3d-schrodinger-10-3` (Dispersive PDEs).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `pde-strichartz-keel-tao-3d-schrodinger-10-3`: Robert Strichartz (Duke Math. J. 44, 1977, linking i∂_t + Δ to Stein–Tomas Fourier restriction on the paraboloid!) and Markus Keel & Terence Tao (Amer. J. Math. 120, 1998, full endpoint 2/q + d/r = d/2) established the symmetric L^{2 + 4/d}_{t,x} dispersive estimate (10/3 in 3D, with Foschi 2007 finding the exact Gaussian maximizer)! -/
def pde_strichartz_3d_10_3_prop (C : ℝ) : Prop :=
  C = (10 : ℝ) / 3

theorem target_bound : pde_strichartz_3d_10_3_prop (10/3) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
