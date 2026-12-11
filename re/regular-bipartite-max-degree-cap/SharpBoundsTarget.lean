/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.RegularBipartiteMaxDegreeCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : RegularBipartiteMaxDegreeCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/regular-bipartite-max-degree-cap/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Balanced n×n Bipartite Simple Graph Maximum Regular Degree Ratio (d / n ≤ C = 1) (`regular-bipartite-max-degree-cap`):
    Exact maximum degree-to-part ratio C = 1 for regular simple bipartite graphs. -/
def RegularBipartiteMaxDegreeCapBound (C : ℝ) : Prop :=
  ∀ (n d : ℕ) (M : Fin n → Fin n → ℕ),
    1 ≤ n →
    (∀ i j : Fin n, M i j = 0 ∨ M i j = 1) →
    (∀ i : Fin n, ∑ j : Fin n, M i j = d) →
    (d : ℝ) ≤ C * (n : ℝ)

theorem target_bound : RegularBipartiteMaxDegreeCapBound 1 := by
  intro n d M hn hM hrow
  let i : Fin n := ⟨0,by omega⟩
  have hd : d ≤ n := by
    rw [← hrow i]
    calc
      _ ≤ ∑ _j : Fin n, (1:ℕ) := Finset.sum_le_sum (fun j _ => by rcases hM i j with h|h <;> simp [h])
      _ = _ := by simp
  rw [one_mul]
  exact_mod_cast hd

theorem coefficient_floor (C : ℝ) (h : RegularBipartiteMaxDegreeCapBound C) : 1 ≤ C := by
  have hh := h 1 1 (fun _ _ => 1) (by decide) (by simp) (by simp)
  simpa using hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
