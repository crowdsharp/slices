/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.GaleRyserPrefixMinCutRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : GaleRyserPrefixMinCutRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/gale-ryser-prefix-min-cut-ratio/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Gale–Ryser Prefix Row-Sum vs. Truncated Column-Capacity Ceiling (∑_{i∈S} r_i ≤ C · ∑_j min(c_j, |S|)) (`gale-ryser-prefix-min-cut-ratio`):
    Exact sharp constant C = 1 in the Gale-Ryser bipartite cut inequality. -/
def GaleRyserPrefixMinCutRatioBound (C : ℝ) : Prop :=
  ∀ (m n : ℕ) (M : Fin m → Fin n → ℕ) (S : Finset (Fin m)),
    (∀ i : Fin m, ∀ j : Fin n, M i j = 0 ∨ M i j = 1) →
    (((∑ i ∈ S, ∑ j : Fin n, M i j : ℕ) : ℝ)) ≤
      C * (((∑ j : Fin n, min (∑ i : Fin m, M i j) S.card : ℕ) : ℝ))

private theorem easy_cut (m n : ℕ) (M : Fin m → Fin n → ℕ) (S : Finset (Fin m))
    (hM : ∀ i j, M i j=0 ∨ M i j=1) :
    (∑ i ∈ S, ∑ j : Fin n, M i j) ≤ ∑ j : Fin n, min (∑ i : Fin m, M i j) S.card := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  apply le_min
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
  · calc
      _ ≤ ∑ _i ∈ S, (1:ℕ) := Finset.sum_le_sum (fun i _ => by rcases hM i j with h|h <;> simp [h])
      _ = _ := by simp

theorem target_bound : GaleRyserPrefixMinCutRatioBound 1 := by
  intro m n M S hM
  rw [one_mul]
  exact_mod_cast easy_cut m n M S hM

theorem coefficient_floor (C : ℝ) (h : GaleRyserPrefixMinCutRatioBound C) : 1 ≤ C := by
  have hh := h 1 1 (fun _ _ => 1) Finset.univ (by simp)
  simpa using hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
