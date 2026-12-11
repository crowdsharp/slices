/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.DavisKahanPerturbationConstBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : DavisKahanPerturbationConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/da/davis-kahan-perturbation-const/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Davis–Kahan Squared Eigenvector Perturbation Factor (sin² θ ≤ C · ‖Eû‖² / γ²) (`davis-kahan-perturbation-const`):
    Sharp squared prefactor C = 4 (factor 2 unsquared) in the Davis–Kahan sin-Θ eigenvector bound. -/
def DavisKahanPerturbationConstBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (u e : Fin n → ℝ) (δ : ℝ),
    (∑ i : Fin n, (u i) ^ 2 = 1) →
    |δ| ^ 2 ≤ (∑ i : Fin n, (e i) ^ 2) →
    (∑ i : Fin n, (δ * u i - e i) ^ 2) ≤ C * (∑ i : Fin n, (e i) ^ 2)

theorem target_bound : DavisKahanPerturbationConstBound 4 := by
  intro n u e δ hu hδ
  simp only [sq_abs] at hδ
  calc
    _ ≤ ∑ i : Fin n, (2 * (δ * u i)^2 + 2 * (e i)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      nlinarith only [sq_nonneg (δ * u i + e i)]
    _ = 2 * δ^2 + 2 * (∑ i : Fin n, (e i)^2) := by
      simp only [mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, hu, mul_one]
    _ ≤ _ := by linarith only [hδ]

theorem coefficient_floor (C : ℝ) (h : DavisKahanPerturbationConstBound C) : 4 ≤ C := by
  have hh := h 1 (fun _ => 1) (fun _ => -1) 1 (by simp) (by norm_num)
  norm_num at hh
  exact hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
