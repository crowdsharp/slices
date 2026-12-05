/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-green-tao-consec-primes-ap-10/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: a 10-term arithmetic progression of primes `p + j·d` (`j = 0..9`)
    with `d > 0` and starting prime `p ≤ C` (famous witness: `199 + 210·j`). -/
def B23GreenTaoConsecPrimesAp10Bound (C : ℝ) : Prop :=
  ∃ p d : ℕ, 0 < d ∧ (∀ j : Fin 10, (p + j.1 * d).Prime) ∧ (p : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23GreenTaoConsecPrimesAp10Bound (199 : ℝ) := by
  refine ⟨199, 210, by norm_num, ?_, by norm_num⟩
  intro j
  fin_cases j <;> decide

#print axioms SharpBounds.target_bound
