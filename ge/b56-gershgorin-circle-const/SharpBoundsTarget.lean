import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Gershgorin's Circle Theorem:
    if `A x = λ x` with `x ≠ 0` (`A : Matrix (Fin n) (Fin n) ℂ`), then
    `∃ i, ‖λ - A i i‖ ≤ C · ∑_{j ≠ i} ‖A i j‖` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (lam : ℂ),
    (∃ i, x i ≠ 0) →
    (∀ i, (∑ j : Fin n, A i j * x j) = lam * x i) →
    ∃ i : Fin n, ‖lam - A i i‖ ≤ C * ∑ j ∈ Finset.univ.erase i, ‖A i j‖

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro n A x lam ⟨j,hj⟩ hEq
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun k => ‖x k‖) ⟨j,Finset.mem_univ _⟩
  have hip : 0 < ‖x i‖ := (norm_pos_iff.mpr hj).trans_le (hi _ (Finset.mem_univ _))
  refine ⟨i,?_⟩
  rw [one_mul]
  apply le_of_mul_le_mul_right _ hip
  have hs := Finset.sum_erase_add Finset.univ (fun j => A i j*x j) (Finset.mem_univ i)
  rw [hEq,← eq_sub_iff_add_eq,← sub_mul] at hs
  calc
    _ = ‖∑ j ∈ Finset.univ.erase i, A i j*x j‖ := by rw [← norm_mul,← hs]
    _ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖) := by
      simpa only [norm_mul] using norm_sum_le (Finset.univ.erase i) (fun j => A i j*x j)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hi _ (Finset.mem_univ _)) (norm_nonneg _))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
