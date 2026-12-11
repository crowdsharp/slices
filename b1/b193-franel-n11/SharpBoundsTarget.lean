/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fr/b193-franel-n11/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Franel Number a_11 = ∑ C(11, k)³ (n = 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (11 + 1), (Nat.choose 11 k) ^ 3 : ℕ) : ℝ)

theorem target_bound : target_pred 278415920 := by
  unfold target_pred
  have hcount : (∑ k ∈ Finset.range (11 + 1), (Nat.choose 11 k) ^ 3 : ℕ) = 278415920 := by
    decide +kernel
  rw [hcount]
  norm_num

#print axioms target_bound

end SharpBounds
