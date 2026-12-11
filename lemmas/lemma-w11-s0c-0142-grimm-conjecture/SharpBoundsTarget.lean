import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0142-grimm-conjecture`) feeding `summit-grimm-conjecture` (Grimm's Conjecture (Distinct Prime Factors in Composite Runs)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 14, Base m = 5) -/
def w11_s0c_0142_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((14 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (5 : ℝ) * (A (j + 1) - A j))) =
      (14 : ℝ) * (A N * B N - A 0 * B 0) + (5 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0142_spec := by
  intro N u v
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
