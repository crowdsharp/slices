import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic


namespace CrowdSharp.Lemmas

/-- Gershgorin Max-Coordinate Step: |λ - A_ii| |x_i| ≤ ∑_{j≠i} |A_ij| |x_j| -/
noncomputable def lemma_gershgorin_max_coord_spec : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (lam : ℂ) (i : Fin n),
    (∑ j : Fin n, A i j * x j) = lam * x i →
    ‖lam - A i i‖ * ‖x i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖

theorem target_lemma : lemma_gershgorin_max_coord_spec := by
  intro n A x lam i h
  have hs := Finset.sum_erase_add Finset.univ (fun j => A i j*x j) (Finset.mem_univ i)
  rw [h,← eq_sub_iff_add_eq,← sub_mul] at hs
  rw [← norm_mul,← hs]
  simpa only [norm_mul] using norm_sum_le (Finset.univ.erase i) (fun j => A i j*x j)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
