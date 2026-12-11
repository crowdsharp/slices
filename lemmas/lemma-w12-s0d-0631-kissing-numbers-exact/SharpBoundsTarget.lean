import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0631-kissing-numbers-exact`) feeding `summit-kissing-numbers-exact` (Exact Kissing Numbers τ_2, τ_3, τ_4, τ_8 & τ_24):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (17, 17)) -/
def w12_s0d_0631_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((17 : ℝ) * u i + (17 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((17 : ℝ) * u i - (17 : ℝ) * v i) ^ 2) =
      (578 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (578 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0631_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
