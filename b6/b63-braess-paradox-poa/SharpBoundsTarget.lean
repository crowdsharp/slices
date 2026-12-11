/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/br/b63-braess-paradox-poa/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Roughgarden–Tardos affine routing PoA core inequality: `∀ x y ≥ 0, x * y ≤ x^2 + ((C - 1) / C) * y^2`?
    Exact Pigou smoothness form: `∀ x y ≥ 0, x * y ≤ (3/4) * x^2 + (1/3) * y^2` and `y * (1 - y) ≤ 1/4` -> `1 / (1 - 1/4) ≤ C` (`C = 4/3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    x * y ≤ x ^ 2 + (1 - 1 / C) * y ^ 2

theorem target_bound : target_pred (4/3) := by
  intro x y hx hy
  norm_num
  nlinarith only [sq_nonneg (x - y / 2)]

#print axioms target_bound

end SharpBounds
