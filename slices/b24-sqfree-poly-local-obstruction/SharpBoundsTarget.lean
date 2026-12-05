/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-sqfree-poly-local-obstruction/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: `n² + 1` has no fixed prime-square divisor (`∀ p prime, ∃ n, ¬ p² ∣ n² + 1`). -/
def B24SqfreePolyLocalObstructionBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p ^ 2 ∣ n ^ 2 + 1)

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24SqfreePolyLocalObstructionBound (1 : ℝ) := by
  refine ⟨rfl, ?_⟩
  intro p hp
  refine ⟨p, ?_⟩
  intro h
  have h1 : p ^ 2 ∣ 1 := by simpa using Nat.dvd_sub h (dvd_refl (p ^ 2))
  have hlt : 1 < p ^ 2 := by nlinarith [hp.two_le]
  exact (ne_of_gt hlt) (Nat.dvd_one.mp h1)

#print axioms SharpBounds.target_bound
