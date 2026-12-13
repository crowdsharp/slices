/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-mill-ns-prodi-serrin-to-ess-l3`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Prodi–Serrin Critical Index (1) → Escauriaza–Seregin–Šverák L³ Endpoint
CrowdSharp Parametric Transfer Bridge `B-166` (`bridge-mill-ns-prodi-serrin-to-ess-l3`): `mill-ns-prodi-serrin-scaling-sum` -> `mill-ns-ess-l3-endpoint-exp`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-mill-ns-prodi-serrin-to-ess-l3`: Setting p = ∞ in 2/p + 3/q = C_PS pins the scale-invariant spatial Lebesgue endpoint at q = 3 / C_PS. -/
def target_bound : Prop :=
  ∀ u : ℝ, (0.5 : ℝ) ≤ u → u ≤ (1.5 : ℝ) →
    ((1.0 : ℝ) * u + (0.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u hu _
  apply ne_of_gt
  norm_num at hu ⊢
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
