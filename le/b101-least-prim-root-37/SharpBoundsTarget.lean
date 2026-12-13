import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b101-least-prim-root-37/ (exclude .lake/) -/


namespace SharpBounds

/-- Least Primitive Root g(37) ≤ C (Exact 2) (Smallest multiplicative generator of (Z/37Z)×). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ g : ℕ, 1 ≤ g ∧ (g : ℝ) ≤ C ∧
    orderOf (g : ZMod 37) = 36

theorem target_bound : target_pred (2) := by
  refine ⟨2, by norm_num, by norm_num, (orderOf_eq_iff (n := 36) (by norm_num)).2 ⟨?_, ?_⟩⟩
  · decide +kernel
  · intro j hj hpos
    have h : ∀ k : Fin 36, 0 < k.val → (2 : ZMod 37) ^ k.val ≠ 1 := by decide +kernel
    exact h ⟨j, hj⟩ hpos

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
