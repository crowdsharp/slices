import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.RockPaperScissorsSkewValueCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : RockPaperScissorsSkewValueCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/rock-paper-scissors-skew-value-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Symmetric Skew-Symmetric Zero-Sum Game (Aᵀ = −A) Minimax Value Ceiling (max_p min_q pᵀ A q ≤ C = 0) (`rock-paper-scissors-skew-value-cap`):
    Exact universal minimax ceiling C = 0 for all skew-symmetric zero-sum games. -/
def RockPaperScissorsSkewValueCapBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (p : Fin n → ℝ),
    1 ≤ n →
    (∀ i j : Fin n, A j i = -A i j) →
    (∀ i : Fin n, 0 ≤ p i) → (∑ i : Fin n, p i = 1) →
    ∃ q : Fin n → ℝ,
      (∀ j : Fin n, 0 ≤ q j) ∧ (∑ j : Fin n, q j = 1) ∧
      (∑ i : Fin n, ∑ j : Fin n, p i * A i j * q j) ≤ C

theorem target_bound : RockPaperScissorsSkewValueCapBound (0) := by
  intro n A p _ hA hp hone
  refine ⟨p, hp, hone, ?_⟩
  let v := ∑ i : Fin n, ∑ j : Fin n, p i * A i j * p j
  change v ≤ 0
  have he : v = -v := by
    calc
      _ = ∑ j : Fin n, ∑ i : Fin n, p i * A i j * p j := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, -(p j * A j i * p i) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [hA i j]
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib, v]
  linarith only [he]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
