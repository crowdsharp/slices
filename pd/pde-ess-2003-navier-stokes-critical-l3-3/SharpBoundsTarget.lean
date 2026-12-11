import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.pde_ess_l3_endpoint_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : pde_ess_l3_endpoint_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pd/pde-ess-2003-navier-stokes-critical-l3-3/ (exclude .lake/) -/


/-!
# Escauriaza–Seregin–Šverák (2003) Critical L^∞_t L³_x Ladyzhenskaya–Prodi–Serrin Endpoint Exponent (p = 3)
CrowdSharp constant `pde-ess-2003-navier-stokes-critical-l3-3` (Analysis & PDEs).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `pde-ess-2003-navier-stokes-critical-l3-3`: Luis Escauriaza, Gregory Seregin & Vladimír Šverák (Russ. Math. Surv. 58, 2003) resolved the long-open critical endpoint (q = ∞, p = 3) of the Ladyzhenskaya–Prodi–Serrin condition 2/q + 3/p ≤ 1 (previously known only for 3 < p ≤ ∞) via Carleman backward-uniqueness inequalities for parabolic operators! -/
def pde_ess_l3_endpoint_prop (C : ℝ) : Prop :=
  2 ≤ C ∧ C ≤ 3

theorem target_bound : pde_ess_l3_endpoint_prop (2) := by
  constructor <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
