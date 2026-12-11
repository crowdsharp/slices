import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0108-squarefree-gaps`) feeding `summit-squarefree-gaps` (Gaps Between Squarefree Numbers (Filaseta–Trifonov)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 23, Base m = 4) -/
def w11_s0c_0108_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((23 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (4 : ℝ) * (A (j + 1) - A j))) =
      (23 : ℝ) * (A N * B N - A 0 * B 0) + (4 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0108_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
