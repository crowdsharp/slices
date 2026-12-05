/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-brocard-brown-3-solutions/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least `K` distinct positive solutions `(n, m)` to
    Brocard's equation `n! + 1 = m²` (`K = 3`: `(4,5)`, `(5,11)`, `(7,71)`). -/
def B24BrocardBrown3SolutionsBound (K : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ),
    K ≤ (S.card : ℝ) ∧
    ∀ p ∈ S, 0 < p.1 ∧ Nat.factorial p.1 + 1 = p.2 ^ 2

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24BrocardBrown3SolutionsBound (3 : ℝ) := by
  refine ⟨({(4, 5), (5, 11), (7, 71)} : Finset (ℕ × ℕ)), ?_, ?_⟩
  · have hc : ({(4, 5), (5, 11), (7, 71)} : Finset (ℕ × ℕ)).card = 3 := by decide
    rw [hc]
    norm_num
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    all_goals decide

#print axioms SharpBounds.target_bound
