import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.mphys_smirnov_ising_sle3_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : mphys_smirnov_ising_sle3_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mp/mphys-chelkak-smirnov-2012-2d-ising-interface-sle-3/ (exclude .lake/) -/


/-!
# Smirnov (Ann. of Math. 2010) & Chelkak–Smirnov (Invent. Math. 2012) Critical 2D Ising Spin Interface SLE Parameter (κ = 3)
CrowdSharp constant `mphys-chelkak-smirnov-2012-2d-ising-interface-sle-3` (Conformal Field Theory & Statistical Mechanics).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `mphys-chelkak-smirnov-2012-2d-ising-interface-sle-3`: Stanislav Smirnov (Ann. of Math. 172, 2010, Fields Medal 2010) and Dmitry Chelkak & Stanislav Smirnov (Invent. Math. 189, 2012; Chelkak–Duminil-Copin–Hongler–Kemppainen–Smirnov 2014) introduced discrete s-holomorphic fermionic observables on isoradial graphs to prove universal conformal invariance of the critical 2D Ising model, showing spin interfaces converge to SLE_3 (while FK-Ising cluster boundaries converge to dual SLE_{16/3})! -/
def mphys_smirnov_ising_sle3_prop (C : ℝ) : Prop :=
  C = 3

theorem target_bound : mphys_smirnov_ising_sle3_prop (3) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
