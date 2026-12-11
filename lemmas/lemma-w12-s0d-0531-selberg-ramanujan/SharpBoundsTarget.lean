import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0531-selberg-ramanujan`) feeding `summit-selberg-ramanujan` (Selberg Eigenvalue & Ramanujan-Petersson):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (40, 14)) -/
def w12_s0d_0531_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((40 : ℝ) * u i + (14 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((40 : ℝ) * u i - (14 : ℝ) * v i) ^ 2) =
      (3200 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (392 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0531_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
