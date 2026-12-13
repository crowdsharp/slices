import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0157-kneser-poulsen-unequal-radii`) feeding `summit-kneser-poulsen-unequal-radii` (Kneser–Poulsen Contracting Euclidean Ball-Union Volume Conjecture (d ≥ 3)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (35, 5)) -/
def w12_s0d_0157_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((35 : ℝ) * u i + (5 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((35 : ℝ) * u i - (5 : ℝ) * v i) ^ 2) =
      (2450 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (50 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0157_spec := by
  intro d u v
  calc
    _ = ∑ i, (((35 : ℝ) * u i + 5 * v i) ^ 2 + (35 * u i - 5 * v i) ^ 2) :=
      Finset.sum_add_distrib.symm
    _ = ∑ i, ((2450 : ℝ) * (u i) ^ 2 + 50 * (v i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

#print axioms target_lemma
end CrowdSharp.Lemmas
