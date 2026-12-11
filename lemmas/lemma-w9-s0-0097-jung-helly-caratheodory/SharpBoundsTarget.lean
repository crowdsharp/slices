import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0097-jung-helly-caratheodory`) feeding `summit-jung-helly-caratheodory` (Jung Circumradius, John Ellipsoid, Carathéodory & Radon):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (24, 4)) -/
def w9_s0_0097_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((24 : ℝ) * u i + (4 : ℝ) * v i) ^ 2 + ((24 : ℝ) * u i - (4 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((576 : ℝ) * (u i) ^ 2 + (16 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_0097_spec := by
  intro d u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
