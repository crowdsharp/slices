/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b205-balanced-trinomial-n4/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Trinomial Coefficient (3·4)! / (4!)³ (n = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Nat.choose (3 * 4) 4 * Nat.choose (2 * 4) 4 : ℕ) : ℝ)

set_option maxRecDepth 2048 in
theorem target_bound : target_pred 34650 := by
  unfold target_pred
  norm_num [Nat.choose_eq_factorial_div_factorial (show 4 ≤ 3 * 4 by decide),
    Nat.choose_eq_factorial_div_factorial (show 4 ≤ 2 * 4 by decide), Nat.factorial]

#print axioms target_bound

end SharpBounds
