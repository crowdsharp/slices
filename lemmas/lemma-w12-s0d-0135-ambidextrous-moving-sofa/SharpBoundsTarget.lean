import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0135-ambidextrous-moving-sofa`) feeding `summit-ambidextrous-moving-sofa` (Conway–Romik Ambidextrous Moving Sofa Maximum-Area Problem):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (13, 5)) -/
def w12_s0d_0135_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((13 : ℝ) * u i + (5 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((13 : ℝ) * u i - (5 : ℝ) * v i) ^ 2) =
      (338 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (50 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0135_spec := by
  intro d u v
  calc
    _ = ∑ i, (((13 : ℝ) * u i + 5 * v i) ^ 2 + (13 * u i - 5 * v i) ^ 2) :=
      Finset.sum_add_distrib.symm
    _ = ∑ i, ((338 : ℝ) * (u i) ^ 2 + 50 * (v i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

#print axioms target_lemma
end CrowdSharp.Lemmas
