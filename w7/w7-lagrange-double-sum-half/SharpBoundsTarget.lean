/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-lagrange-double-sum-half/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Double-Sum Normalization Factor in Lagrange's Identity (Exact C = 1/2) (`w7-lagrange-double-sum-half`):
    Because each unordered pair {i, j} appears twice in ∑_{i, j}, the exact normalization factor is C = 1/2. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 1 / 2 ∧ ∀ (n : ℕ) (a b : Fin n → ℝ),
    C * (Finset.univ.sum (fun i => Finset.univ.sum (fun j => (a i * b j - a j * b i) ^ 2))) ≤
    (Finset.univ.sum (fun i => (a i) ^ 2)) * (Finset.univ.sum (fun i => (b i) ^ 2)) - (Finset.univ.sum (fun i => a i * b i)) ^ 2

private theorem lagrange_identity (n : ℕ) (a b : Fin n → ℝ) :
    2 * ((∑ i, (a i)^2) * (∑ i, (b i)^2) - (∑ i, a i*b i)^2) =
      ∑ i, ∑ j, (a i*b j-a j*b i)^2 := by
  have h (i : Fin n) :
      (∑ j, (a i*b j-a j*b i)^2) =
        (a i)^2 * (∑ j, (b j)^2) - (2 * (a i*b i)) * (∑ j, a j*b j) +
         (b i)^2 * (∑ j, (a j)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem target_bound : target_pred (1/2) := by
  refine ⟨le_rfl, fun n a b => le_of_eq ?_⟩
  rw [← lagrange_identity n a b]
  ring

end SharpBounds

#print axioms SharpBounds.target_bound
