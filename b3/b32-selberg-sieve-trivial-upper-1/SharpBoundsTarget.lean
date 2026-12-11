/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/se/b32-selberg-sieve-trivial-upper-1/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Classical

namespace SharpBounds

/-- Exact Selberg `Λ²` upper-bound constant `C` (`C = 1` exact) for arbitrary finite sets `A` and weights `lam 1 = 1`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (P : ℕ) (lam : ℕ → ℝ) (A : Finset ℕ), 1 ≤ P → lam 1 = 1 →
    ((A.filter (fun n => Nat.Coprime n P)).card : ℝ) ≤
      C * (∑ n ∈ A, (∑ d ∈ (Nat.gcd n P).divisors, lam d) ^ 2)

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, ?_⟩
  intro P lam A _ hlam
  rw [one_mul]
  calc
    _ = ∑ n ∈ A, (if Nat.Coprime n P then (1 : ℝ) else 0) :=
      (Finset.sum_boole _ _).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n _
      by_cases h : Nat.Coprime n P
      · rw [ite_eq_left h, h.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton, hlam, one_pow]
      · rw [ite_eq_right h]
        exact sq_nonneg _

#print axioms target_bound

end SharpBounds
