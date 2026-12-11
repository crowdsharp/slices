import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Positivity.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under qu/b33-quadratic-cyclotomic-conductor-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Kronecker–Weber Conductor Multiplier for Prime-Square-Free Quadratic Extensions ℚ(√d) ⊆ ℚ(ζ_{C·|d|}) (`|disc(Q(sqrt(d)))| <= C * |d|  for all squarefree d != 0, 1  (exact C = 4)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ d : ℤ, Squarefree d → d ≠ 1 → (if d % 4 = 1 then (|d| : ℝ) else 4 * (|d| : ℝ)) ≤ C * (|d| : ℝ)

theorem target_bound : target_pred (4) := by
  refine ⟨by norm_num, ?_⟩
  intro d _ _
  split
  · have h : (0 : ℝ) ≤ (|d| : ℝ) := by positivity
    linarith only [h]
  · exact le_rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
