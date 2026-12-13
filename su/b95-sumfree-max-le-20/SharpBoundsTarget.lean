import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b95-sumfree-max-le-20/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Sum-Free Subset of [1, 20] ≥ C (Exact 10) (Exact maximum sum-free subset of [1, 20] has size ⌈20/2⌉ = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ a ≤ 20) ∧
    (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) ∧
    C ≤ (A.card : ℝ)

theorem target_bound : target_pred (10) := by
  refine ⟨{1, 3, 5, 7, 9, 11, 13, 15, 17, 19}, by decide +kernel, by decide +kernel, ?_⟩
  have h : ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19} : Finset ℕ).card = 10 := by decide +kernel
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
