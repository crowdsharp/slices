/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b205-balanced-trinomial-n10/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Trinomial Coefficient (3·10)! / (10!)³ (n = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Nat.choose (3 * 10) 10 * Nat.choose (2 * 10) 10 : ℕ) : ℝ)

set_option maxRecDepth 2048 in
theorem target_bound : target_pred 5550996791340 := by
  unfold target_pred
  norm_num [Nat.choose_eq_factorial_div_factorial (show 10 ≤ 3 * 10 by decide),
    Nat.choose_eq_factorial_div_factorial (show 10 ≤ 2 * 10 by decide), Nat.factorial]

#print axioms target_bound

end SharpBounds
