import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1216-erdos-turan-additive-bases`) feeding `summit-erdos-turan-additive-bases` (Erdős–Turán Conjecture on Order-2 Additive Bases (Erdős #28)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 13, Base m = 30) -/
def w11_s0c_1216_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((13 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (30 : ℝ) * (A (j + 1) - A j))) =
      (13 : ℝ) * (A N * B N - A 0 * B 0) + (30 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_1216_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
