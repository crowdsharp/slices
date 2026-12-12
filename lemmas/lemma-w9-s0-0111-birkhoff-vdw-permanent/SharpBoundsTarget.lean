import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0111-birkhoff-vdw-permanent`) feeding `summit-birkhoff-vdw-permanent` (Birkhoff–von Neumann, Doubly Stochastic Contraction & Van der Waerden):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (38, 4)) -/
def w9_s0_0111_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((38 : ℝ) * u i + (4 : ℝ) * v i) ^ 2 + ((38 : ℝ) * u i - (4 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((1444 : ℝ) * (u i) ^ 2 + (16 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_0111_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
