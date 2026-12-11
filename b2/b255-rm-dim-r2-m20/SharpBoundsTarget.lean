/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/rm/b255-rm-dim-r2-m20/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SharpBounds

/-- Reed–Muller Dimension dim RM(2, 20) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ i ∈ Finset.range (2 + 1), ((Nat.choose 20 i) : ℝ))

private theorem partial_choose (n : ℕ) :
    (∑ i ∈ Finset.range (2 + 1), ((Nat.choose n i) : ℝ)) =
      1 + (n : ℝ) + (Nat.choose n 2 : ℝ) := by
  simp [Finset.sum_range_succ]
theorem target_bound : target_pred 211 := by
  unfold target_pred
  rw [partial_choose]
  rw [show Nat.choose 20 2 = 190 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_bound

end SharpBounds
