import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0221-kalai-3d-centrally-symmetric-faces`) feeding `summit-kalai-3d-centrally-symmetric-faces` (Kalai's 3ᵈ Total Faces Conjecture for Centrally Symmetric Convex Polytopes):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (17, 7)) -/
def w12_s0d_0221_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((17 : ℝ) * u i + (7 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((17 : ℝ) * u i - (7 : ℝ) * v i) ^ 2) =
      (578 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (98 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0221_spec := by
  intro d u v
  calc
    _ = ∑ i, (((17 : ℝ) * u i + 7 * v i) ^ 2 + (17 * u i - 7 * v i) ^ 2) :=
      Finset.sum_add_distrib.symm
    _ = ∑ i, ((578 : ℝ) * (u i) ^ 2 + 98 * (v i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

#print axioms target_lemma
end CrowdSharp.Lemmas
