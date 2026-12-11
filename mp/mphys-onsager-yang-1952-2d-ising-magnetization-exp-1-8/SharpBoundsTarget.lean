import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.mphys_onsager_yang_beta_1_8_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : mphys_onsager_yang_beta_1_8_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mp/mphys-onsager-yang-1952-2d-ising-magnetization-exp-1-8/ (exclude .lake/) -/


/-!
# Onsager (1949) & C. N. Yang (Phys. Rev. 1952) Exact 2D Ising Spontaneous Magnetization Critical Exponent (β = 1/8)
CrowdSharp constant `mphys-onsager-yang-1952-2d-ising-magnetization-exp-1-8` (Statistical Mechanics & Integrable Lattice Models).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `mphys-onsager-yang-1952-2d-ising-magnetization-exp-1-8`: Lars Onsager famously chalked M(T) = (1 − k²)^{1/8} on a blackboard at a 1949 Cornell conference without publishing a proof, and Chen Ning Yang (Phys. Rev. 85:808–816, 1952, Nobel Prize 1957) gave the first complete tour-de-force transfer-matrix / Toeplitz-determinant proof (later streamlined via Szegő's strong limit theorem by Montroll, Potts & Ward 1963) proving β = 1/8—shattering Landau's universal mean-field β = 1/2! -/
def mphys_onsager_yang_beta_1_8_prop (C : ℝ) : Prop :=
  C = (1 : ℝ) / 8

theorem target_bound : mphys_onsager_yang_beta_1_8_prop (1/8) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
