import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0734-ode-stability-rootfinding`) feeding `summit-ode-stability-rootfinding` (Runge–Kutta A-Stability, Dahlquist Barriers & Root-Finding Summit):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (38, 19)) -/
def w12_s0d_0734_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((38 : ℝ) * u i + (19 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((38 : ℝ) * u i - (19 : ℝ) * v i) ^ 2) =
      (2888 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (722 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0734_spec := by
  intro d u v
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
