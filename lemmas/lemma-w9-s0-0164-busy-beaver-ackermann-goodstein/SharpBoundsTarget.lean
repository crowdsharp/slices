import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0164-busy-beaver-ackermann-goodstein`) feeding `summit-busy-beaver-ackermann-goodstein` (Busy Beaver BB(1..5), Ackermann & Goodstein Computability Summit):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (17, 6)) -/
def w9_s0_0164_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((17 : ℝ) * u i + (6 : ℝ) * v i) ^ 2 + ((17 : ℝ) * u i - (6 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((289 : ℝ) * (u i) ^ 2 + (36 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_0164_spec := by
  intro d u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
