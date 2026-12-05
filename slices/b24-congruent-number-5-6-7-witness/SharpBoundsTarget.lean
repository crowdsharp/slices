/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-congruent-number-5-6-7-witness/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least `K` distinct positive integers `n` are congruent numbers
    (area of a rational right triangle: `a² + b² = c²` and `a*b/2 = n`; `K = 3` for `{5, 6, 7}`). -/
def B24CongruentNumber567WitnessBound (K : ℝ) : Prop :=
  ∃ S : Finset ℕ, K ≤ (S.card : ℝ) ∧
    ∀ n ∈ S, 0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (n : ℚ)

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24CongruentNumber567WitnessBound (3 : ℝ) := by
  refine ⟨({5, 6, 7} : Finset ℕ), ?_, ?_⟩
  · rw [show ({5, 6, 7} : Finset ℕ).card = 3 by decide]
    norm_num
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · refine ⟨by decide, 3/2, 20/3, 41/6, ?_⟩ <;> norm_num
    · refine ⟨by decide, 3, 4, 5, ?_⟩ <;> norm_num
    · refine ⟨by decide, 35/12, 24/5, 337/60, ?_⟩ <;> norm_num

#print axioms SharpBounds.target_bound
