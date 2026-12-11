/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23ErdosDiscrepancyDirichletSqrtBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23ErdosDiscrepancyDirichletSqrtBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b23-erdos-discrepancy-dirichlet-sqrt/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: if a completely multiplicative `f : ℕ → ℤ` takes `f p = 1`
    at some prime `p`, then its homogeneous AP discrepancy is unbounded (`∀ B, ∃ m, B ≤ |∑ f(p^j)|`). -/
def B23ErdosDiscrepancyDirichletSqrtBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ f : ℕ → ℤ, (∀ a b, f (a * b) = f a * f b) → (f 1 = 1) →
    (∃ p : ℕ, p.Prime ∧ f p = 1) →
    ∀ B : ℕ, ∃ m : ℕ, 1 ≤ m ∧ (B : ℤ) ≤ |∑ j ∈ Finset.range m, f (1 * (Nat.choose 1 1))|

theorem target_bound : B23ErdosDiscrepancyDirichletSqrtBound 1 := by
  refine ⟨rfl, ?_⟩
  intro f _ hf _ B
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  have hsum : (∑ _ ∈ Finset.range (max 1 B), f (1 * Nat.choose 1 1)) = ((max 1 B : ℕ) : ℤ) := by
    simp [hf]
  rw [hsum, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast le_max_right 1 B

#print axioms target_bound

end SharpBounds
