/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-erdos-moser-trivial-1-2-3/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
namespace SharpBounds

/-- Airtight Mathlib-bound spec: for `k = 1`, `∑_{j=1}^{m-1} j = m` has unique positive solution
    `m = 3` (`C = 3`). -/
def B24ErdosMoserTrivial123Bound (C : ℝ) : Prop :=
  ∃ m : ℕ, 1 < m ∧ (∑ j ∈ Finset.Ico 1 m, j) = m ∧
    (∀ m' : ℕ, 1 < m' → (∑ j ∈ Finset.Ico 1 m', j) = m' → m' = m) ∧
    (m : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24ErdosMoserTrivial123Bound (3 : ℝ) := by
  refine ⟨3, by decide, by decide, ?_, by norm_num⟩
  intro m hm hsum
  have hset : Finset.Ico 1 m ⊆ Finset.range m := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hzero : (∑ i ∈ Finset.range m, i) = ∑ i ∈ Finset.Ico 1 m, i := by
    symm
    apply Finset.sum_subset hset
    intro i hi hn
    have ht := Finset.mem_range.mp hi
    have hz : i = 0 := by by_contra! hh; exact hn (Finset.mem_Ico.mpr ⟨by omega, ht⟩)
    exact hz
  have h := Finset.sum_range_id_mul_two m
  rw [hzero, hsum] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega : m * (m - 1) = m * 2) |> fun hh => by omega

#print axioms SharpBounds.target_bound
