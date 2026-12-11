/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MultilinearPoincareTotalInfluenceFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MultilinearPoincareTotalInfluenceFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mu/multilinear-poincare-total-influence-floor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Hypercube Fourier Poincaré Total-Influence-to-Variance Floor (∑_i Inf_i(f) ≥ C · Var(f)) (`multilinear-poincare-total-influence-floor`):
    Exact sharp Poincaré constant C = 1 bounding total coordinate influence below by Fourier variance. -/
def MultilinearPoincareTotalInfluenceFloorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (coef : Finset (Fin n) → ℝ),
    C * (∑ S ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.Nonempty), (coef S) ^ 2) ≤
      ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T), (coef S) ^ 2

private theorem countInfluence (n : ℕ) (coef : Finset (Fin n) → ℝ) :
    (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T), (coef S)^2) =
      ∑ S : Finset (Fin n), (S.card : ℝ) * (coef S)^2 := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter]
  have he : (Finset.univ.filter (fun i => i ∈ S)) = S := by ext i; simp
  rw [he]
  simp [nsmul_eq_mul]

theorem target_bound : MultilinearPoincareTotalInfluenceFloorBound 1 := by
  intro n coef
  rw [one_mul, countInfluence, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : S.Nonempty
  · rw [ite_eq_left hS]
    have hs : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (sq_nonneg (coef S))
  · rw [ite_eq_right hS]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem coefficient_ceiling (C : ℝ) (h : MultilinearPoincareTotalInfluenceFloorBound C) : C ≤ 1 := by
  have h' := h 1 (fun _ => 1)
  have hS : (Finset.univ.filter (fun S : Finset (Fin 1) => S.Nonempty)) = {Finset.univ} := by decide
  have hT : (Finset.univ.filter (fun S : Finset (Fin 1) => (0 : Fin 1) ∈ S)) = {Finset.univ} := by decide
  rw [hS, Fin.sum_univ_one, hT] at h'
  simpa using h'

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
