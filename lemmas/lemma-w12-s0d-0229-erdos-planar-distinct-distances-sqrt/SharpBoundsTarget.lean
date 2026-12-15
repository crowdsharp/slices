import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0229-erdos-planar-distinct-distances-sqrt`) feeding `summit-erdos-planar-distinct-distances-sqrt-log` (Erdős Planar Distinct Distances Exact Log-Exponent Conjecture (#89, |Δ(P)| ≫ n / √(log n))):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (25, 7)) -/
def w12_s0d_0229_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((25 : ℝ) * u i + (7 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((25 : ℝ) * u i - (7 : ℝ) * v i) ^ 2) =
      (1250 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (98 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0229_spec := by
  intro d u v
  calc
    _ = ∑ i, (((25 : ℝ) * u i + 7 * v i) ^ 2 + (25 * u i - 7 * v i) ^ 2) :=
      Finset.sum_add_distrib.symm
    _ = ∑ i, ((1250 : ℝ) * (u i) ^ 2 + 98 * (v i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

#print axioms target_lemma
end CrowdSharp.Lemmas
