/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.DoeblinHalfMinorizationRateBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : DoeblinHalfMinorizationRateBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/do/doeblin-half-minorization-rate/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Doeblin ε = 1/2 Minorization One-Step TV Contraction Constant (`doeblin-half-minorization-rate`):
    Exact sharp TV contraction constant C = 1/2 under ε = 1/2 Doeblin minorization. -/
def DoeblinHalfMinorizationRateBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (π₀ μ ν : Fin n → ℝ),
    1 ≤ n →
    (∀ i j : Fin n, 0 ≤ P i j ∧ (1 / 2 : ℝ) * π₀ j ≤ P i j) →
    (∀ i : Fin n, ∑ j : Fin n, P i j = 1) →
    (∑ j : Fin n, π₀ j = 1) →
    (∑ i : Fin n, μ i = 1) → (∑ i : Fin n, ν i = 1) →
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

theorem target_bound : DoeblinHalfMinorizationRateBound (1/2) := by
  intro n P π μ ν _ hp hrow hπ hμ hν
  let R (i j : Fin n) := P i j - (1 / 2 : ℝ) * π j
  have hr : ∀ i j, 0 ≤ R i j := fun i j => sub_nonneg.mpr (hp i j).2
  have hrrow (i : Fin n) : (∑ j : Fin n, R i j) = 1 / 2 := by
    simp only [R, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, hπ, mul_one]
    norm_num
  have hmass : (∑ i : Fin n, (μ i - ν i)) = 0 := by rw [Finset.sum_sub_distrib, hμ, hν, sub_self]
  have he (j : Fin n) :
      (∑ i : Fin n, μ i * P i j) - (∑ i : Fin n, ν i * P i j) =
        ∑ i : Fin n, (μ i - ν i) * R i j := by
    calc
      _ = ∑ i : Fin n, (μ i - ν i) * P i j := by simp only [sub_mul, Finset.sum_sub_distrib]
      _ = _ := by
        simp only [R, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hmass, zero_mul, sub_zero]
  simp only [he]
  have hb := mul_le_mul_of_nonneg_left (kernel_l1 R (fun i => μ i - ν i) (1/2) hr hrrow)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [mul_assoc] using hb

theorem coefficient_floor (C : ℝ) (h : DoeblinHalfMinorizationRateBound C) : (1/2 : ℝ) ≤ C := by
  let P : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3/4 else 1/4
  let π : Fin 2 → ℝ := fun _ => 1/2
  let μ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let ν : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
  have hp (i j : Fin 2) : 0 ≤ P i j ∧ (1/2 : ℝ) * π j ≤ P i j := by
    fin_cases i <;> fin_cases j <;> norm_num [P, π]
  have hrow (i : Fin 2) : (∑ j : Fin 2, P i j) = 1 := by
    fin_cases i <;> norm_num [Fin.sum_univ_two, P]
  have hh := h 2 P π μ ν (by norm_num) hp hrow (by norm_num [Fin.sum_univ_two, π])
    (by norm_num [Fin.sum_univ_two, μ]) (by norm_num [Fin.sum_univ_two, ν])
  norm_num [Fin.sum_univ_two, P, μ, ν] at hh
  linarith

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
