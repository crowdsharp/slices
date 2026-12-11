import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.mphys_adc_phi4_triviality_0_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : mphys_adc_phi4_triviality_0_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mp/mphys-aizenman-duminil-copin-2021-phi4-dim4-triviality-0/ (exclude .lake/) -/


/-!
# Aizenman–Duminil-Copin (Ann. of Math. 2021) 4D Critical Ising & Continuum Φ⁴₄ Connected Ursell Cumulant (0: Marginal Triviality)
CrowdSharp constant `mphys-aizenman-duminil-copin-2021-phi4-dim4-triviality-0` (Constructive Quantum Field Theory & Statistical Mechanics).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `mphys-aizenman-duminil-copin-2021-phi4-dim4-triviality-0`: After Glimm–Jaffe constructed non-Gaussian interacting φ⁴₂ and φ⁴₃ Euclidean QFTs and Aizenman (1981) & Fröhlich (1982) proved triviality in dimensions d ≥ 5, the physically critical spacetime dimension d = 4 stood open for 40 years until Michael Aizenman & Hugo Duminil-Copin (Ann. of Math. 194:163–235, 2021, Fields Medal 2022) proved via a multiscale random-current intersection bound that all continuum scaling limits of critical 4D Ising and lattice φ⁴₄ models are marginally trivial (Gaussian, U₄ ≡ 0)! -/
def mphys_adc_phi4_triviality_0_prop (C : ℝ) : Prop :=
  C = 0

theorem target_bound : mphys_adc_phi4_triviality_0_prop (0) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
