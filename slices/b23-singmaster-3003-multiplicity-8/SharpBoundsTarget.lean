/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-singmaster-3003-multiplicity-8/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: there exists `t ≥ 2` appearing at least `M` distinct times as
    `Nat.choose n k` (`M = 8` achieved at `t = 3003`). -/
def B23Singmaster3003Multiplicity8Bound (M : ℝ) : Prop :=
  ∃ (t : ℕ) (S : Finset (ℕ × ℕ)), 2 ≤ t ∧
    (∀ p ∈ S, Nat.choose p.1 p.2 = t) ∧ M ≤ (S.card : ℝ)

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23Singmaster3003Multiplicity8Bound (8 : ℝ) := by
  refine ⟨3003, ({(3003, 1), (3003, 3002), (78, 2), (78, 76), (15, 5), (15, 10), (14, 6), (14, 8)} : Finset (ℕ × ℕ)), by norm_num, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [Nat.choose_symm] <;> decide
  · have hc : ({(3003, 1), (3003, 3002), (78, 2), (78, 76), (15, 5), (15, 10), (14, 6), (14, 8)} : Finset (ℕ × ℕ)).card = 8 := by decide
    rw [hc]
    norm_num

#print axioms SharpBounds.target_bound
