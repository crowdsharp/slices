/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MarkovTvNonexpansiveCeilingBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MarkovTvNonexpansiveCeilingBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/markov-tv-nonexpansive-ceiling/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Markov Transition Kernel Total-Variation Non-Expansiveness Constant (`markov-tv-nonexpansive-ceiling`):
    Sharp constant C = 1 for Markov kernel total-variation non-expansiveness. -/
def MarkovTvNonexpansiveCeilingBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (μ ν : Fin n → ℝ),
    1 ≤ n →
    (∀ i j : Fin n, 0 ≤ P i j) →
    (∀ i : Fin n, ∑ j : Fin n, P i j = 1) →
    ((1 / 2 : ℝ) * ∑ j : Fin n, |(∑ i : Fin n, μ i * P i j) - (∑ i : Fin n, ν i * P i j)|) ≤
      C * ((1 / 2 : ℝ) * ∑ i : Fin n, |μ i - ν i|)

private theorem kernel_l1 {n : ℕ} (P : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (m : ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j : Fin n, P i j) = m) :
    (∑ j : Fin n, |∑ i : Fin n, d i * P i j|) ≤ m * (∑ i : Fin n, |d i|) := by
  calc
    _ ≤ ∑ j : Fin n, ∑ i : Fin n, |d i * P i j| :=
      Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by
      simp only [abs_mul, abs_of_nonneg (hp _ _)]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum, hrow, mul_comm]

theorem target_bound : MarkovTvNonexpansiveCeilingBound 1 := by
  intro n P μ ν _ hp hrow
  simp only [← Finset.sum_sub_distrib, ← sub_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using kernel_l1 P (fun i => μ i - ν i) 1 hp hrow)
    (by norm_num)

theorem coefficient_floor (C : ℝ) (h : MarkovTvNonexpansiveCeilingBound C) : 1 ≤ C := by
  have hh := h 1 (fun _ _ => 1) (fun _ => 1) (fun _ => 0) (by norm_num)
    (by intro i j; norm_num) (by intro i; simp)
  norm_num at hh
  linarith

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
