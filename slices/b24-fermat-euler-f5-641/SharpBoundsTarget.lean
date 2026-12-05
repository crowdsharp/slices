/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-fermat-euler-f5-641/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: the fifth Fermat number `F₅ = 2^32 + 1` has a non-trivial
    prime divisor `p ≤ C` (Euler 1732: `p = 641`). -/
def B24FermatEulerF5641Bound (C : ℝ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ (2 ^ 32 + 1) ∧ p < 2 ^ 32 + 1 ∧ (p : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24FermatEulerF5641Bound (641 : ℝ) := by
  refine ⟨641, by decide, by decide, by decide, by norm_num⟩

#print axioms SharpBounds.target_bound
