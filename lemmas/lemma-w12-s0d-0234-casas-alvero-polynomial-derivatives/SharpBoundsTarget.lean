import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0234-casas-alvero-polynomial-derivatives`) feeding `summit-casas-alvero-polynomial-derivatives` (Casas–Alvero Polynomial Derivative Common-Root Conjecture):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (30, 7)) -/
def w12_s0d_0234_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((30 : ℝ) * u i + (7 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((30 : ℝ) * u i - (7 : ℝ) * v i) ^ 2) =
      (1800 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (98 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0234_spec := by
  intro d u v
  calc
    _ = ∑ i, (((30 : ℝ) * u i + 7 * v i) ^ 2 + (30 * u i - 7 * v i) ^ 2) :=
      Finset.sum_add_distrib.symm
    _ = ∑ i, ((1800 : ℝ) * (u i) ^ 2 + 98 * (v i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

#print axioms target_lemma
end CrowdSharp.Lemmas
