import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under in/b67-inverse-square-flux-conservation/ (exclude .lake/) -/


namespace SharpBounds

/-- Gauss's inverse-square flux conservation `4*π*r^2 * (Q / (4*π*r^2)) ≥ C * Q` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r Q : ℝ, 0 < r → 0 ≤ Q → C * Q ≤ (4 * Real.pi * r ^ 2) * (Q / (4 * Real.pi * r ^ 2))

theorem target_bound : target_pred (1) := by
  intro r Q hr hQ
  have hpi : 0 < Real.pi := Real.pi_pos
  have h : 0 < 4*Real.pi*r^2 :=
    mul_pos (mul_pos (by norm_num) hpi) (pow_pos hr 2)
  rw [one_mul, mul_div_cancel₀ _ h.ne']

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
