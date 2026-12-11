import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/l1/b74-l1-l2-norm-equiv-rn/ (exclude .lake/) -/


namespace SharpBounds

/-- Sharp ℓ₁-to-ℓ₂ norm equivalence in ℝ⁴: `(|x1|+|x2|+|x3|+|x4|)^2 ≤ C * (x1^2+x2^2+x3^2+x4^2)` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : ℝ,
    (|x₁| + |x₂| + |x₃| + |x₄|) ^ 2 ≤ C * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2)

theorem target_bound : target_pred (4) := by
  intro a b c d
  nlinarith only [sq_abs a,sq_abs b,sq_abs c,sq_abs d,
    sq_nonneg (|a|-|b|),sq_nonneg (|a|-|c|),sq_nonneg (|a|-|d|),
    sq_nonneg (|b|-|c|),sq_nonneg (|b|-|d|),sq_nonneg (|c|-|d|)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
