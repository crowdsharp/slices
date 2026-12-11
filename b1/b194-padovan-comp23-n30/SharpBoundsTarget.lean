/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b194-padovan-comp23-n30/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Padovan {2, 3}-Part Compositions of 30 (n = 30). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ b ∈ Finset.range (30 / 3 + 1), if (30 - 3 * b) % 2 = 0 then Nat.choose ((30 - 3 * b) / 2 + b) b else 0 : ℕ) : ℝ)

theorem target_bound : target_pred 1897 := by
  unfold target_pred
  have h : (∑ b ∈ Finset.range (30 / 3 + 1),
      if (30 - 3 * b) % 2 = 0 then Nat.choose ((30 - 3 * b) / 2 + b) b else 0 : ℕ)
      = 1897 := by decide +kernel
  rw [h]
  norm_num

#print axioms target_bound

end SharpBounds
