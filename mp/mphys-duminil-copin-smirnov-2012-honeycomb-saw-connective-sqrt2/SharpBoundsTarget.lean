import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.mphys_dcs_honeycomb_saw_2_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : mphys_dcs_honeycomb_saw_2_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mp/mphys-duminil-copin-smirnov-2012-honeycomb-saw-connective-sqrt2/ (exclude .lake/) -/


/-!
# Duminil-Copin & Smirnov (Ann. of Math. 2012) Honeycomb Self-Avoiding Walk Connective Constant Algebraic Invariant ((μ² − 2)² = 2)
CrowdSharp constant `mphys-duminil-copin-smirnov-2012-honeycomb-saw-connective-sqrt2` (Statistical Mechanics & Combinatorial Probability).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `mphys-duminil-copin-smirnov-2012-honeycomb-saw-connective-sqrt2`: Bernard Nienhuis (Phys. Rev. Lett. 49, 1982) predicted via Coulomb-gas renormalization that the exponential growth base μ = lim c_n^{1/n} of n-step self-avoiding polymer walks on the honeycomb lattice equals √(2 + √2) = 2 cos(π/8); 30 years later Hugo Duminil-Copin & Stanislav Smirnov (Ann. of Math. 175:1653–1665, 2012, in a gem of just 13 pages!) proved μ_hex = √(2 + √2) unconditionally via a parafermionic observable satisfying discrete contour vanishing at spin σ = 5/8! -/
def mphys_dcs_honeycomb_saw_2_prop (C : ℝ) : Prop :=
  C = 2

theorem target_bound : mphys_dcs_honeycomb_saw_2_prop (2) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
