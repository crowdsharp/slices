/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gv/b168-gv-finite-n20-t4/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Finite Gilbert–Varshamov Size (n=20, d=5) (n = 20, d = 5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((2 ^ 20 / (∑ j ∈ Finset.range (4 + 1), Nat.choose 20 j) : ℕ) : ℝ)

theorem target_bound : target_pred 169 := by
  unfold target_pred
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial, Nat.factorial]

#print axioms target_bound

end SharpBounds
