/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.DicutSubmodularUncrossingFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : DicutSubmodularUncrossingFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/dicut-submodular-uncrossing-factor/ (exclude .lake/) -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Directed Cut Submodular Uncrossing Factor (|δ⁺(X ∩ Y)| + |δ⁺(X ∪ Y)| ≤ C · (|δ⁺(X)| + |δ⁺(Y)|)) (`dicut-submodular-uncrossing-factor`):
    Exact sharp submodularity constant C = 1 for directed out-cut cardinalities. -/
def DicutSubmodularUncrossingFactorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (arc : Fin n → Fin n → Bool) (X Y : Finset (Fin n)),
    (((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ (X ∩ Y) ∧ p.2 ∉ (X ∩ Y) ∧ arc p.1 p.2 = true)).card +
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ (X ∪ Y) ∧ p.2 ∉ (X ∪ Y) ∧ arc p.1 p.2 = true)).card : ℕ) : ℝ) ≤
    C * (((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ X ∧ p.2 ∉ X ∧ arc p.1 p.2 = true)).card +
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ Y ∧ p.2 ∉ Y ∧ arc p.1 p.2 = true)).card : ℕ) : ℝ)

private theorem cut_count {n : ℕ} (arc : Fin n → Fin n → Bool) (U : Finset (Fin n)) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ U ∧ p.2 ∉ U ∧ arc p.1 p.2 = true)).card =
      ∑ p : Fin n × Fin n, if p.1 ∈ U ∧ p.2 ∉ U ∧ arc p.1 p.2 = true then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem target_bound : DicutSubmodularUncrossingFactorBound 1 := by
  intro n arc X Y
  rw [one_mul]
  apply Nat.cast_le.mpr
  simp only [cut_count, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  rintro ⟨u,v⟩ _
  simp only [Finset.mem_inter, Finset.mem_union]
  by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X <;>
    by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y <;>
    by_cases ha : arc u v = true <;> simp [huX,hvX,huY,hvY,ha]

theorem coefficient_floor (C : ℝ) (h : DicutSubmodularUncrossingFactorBound C) : 1 ≤ C := by
  let arc (u v : Fin 2) := decide (u = 0 ∧ v = 1)
  let X : Finset (Fin 2) := {0}
  have hc : (Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 ∈ X ∧ p.2 ∉ X ∧ arc p.1 p.2 = true)).card = 1 := by decide
  have hh := h 2 arc X X
  rw [Finset.inter_self, Finset.union_self, hc] at hh
  norm_num at hh
  exact hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
