import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0747-busy-beaver-ackermann-goodstein`) feeding `summit-busy-beaver-ackermann-goodstein` (Busy Beaver BB(1..5), Ackermann & Goodstein Computability Summit):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (10, 20)) -/
def w12_s0d_0747_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((10 : ℝ) * u i + (20 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((10 : ℝ) * u i - (20 : ℝ) * v i) ^ 2) =
      (200 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (800 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0747_spec := by
  intro d u v
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
