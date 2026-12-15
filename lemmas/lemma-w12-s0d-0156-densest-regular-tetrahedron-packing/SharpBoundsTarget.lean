import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0156-densest-regular-tetrahedron-packing`) feeding `summit-densest-regular-tetrahedron-packing` (3D Congruent Regular Tetrahedron Optimal Packing-Density Problem (Beat Chen–Engel–Glotzer 4000/4671 ≈ 0.856347?)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (34, 5)) -/
def w12_s0d_0156_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((34 : ℝ) * u i + (5 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((34 : ℝ) * u i - (5 : ℝ) * v i) ^ 2) =
      (2312 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (50 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0156_spec := by
  intro d u v
  calc
    _ = ∑ i, (((34 : ℝ) * u i + 5 * v i) ^ 2 + (34 * u i - 5 * v i) ^ 2) :=
      Finset.sum_add_distrib.symm
    _ = ∑ i, ((2312 : ℝ) * (u i) ^ 2 + 50 * (v i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

#print axioms target_lemma
end CrowdSharp.Lemmas
