import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0219-tsirelson-bell-quantum`) feeding `summit-tsirelson-bell-quantum` (Bell–CHSH, Tsirelson 2√2, Mermin–GHZ & Quantum Uncertainty):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 5, Base m = 7) -/
def w11_s0c_0219_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((5 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (7 : ℝ) * (A (j + 1) - A j))) =
      (5 : ℝ) * (A N * B N - A 0 * B 0) + (7 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0219_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
