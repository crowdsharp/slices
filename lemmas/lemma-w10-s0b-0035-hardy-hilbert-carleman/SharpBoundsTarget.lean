import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0035-hardy-hilbert-carleman`) feeding `summit-hardy-hilbert-carleman` (Sharp Discrete Hardy, Hilbert, Carleman & Wirtinger Constants):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (36, 2)) -/
def w10_s0b_0035_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((38 : ℝ)) * ((36 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (2 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((36 : ℝ) * u i + (2 : ℝ) * v i) ^ 2) =
      (72 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

theorem target_lemma : w10_s0b_0035_spec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
