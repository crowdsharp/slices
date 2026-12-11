import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0670-huang-sensitivity-communication`) feeding `summit-huang-sensitivity-communication` (Huang's Sensitivity Theorem, Fooling Sets & Minimax Duality):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (15, 18)) -/
def w12_s0d_0670_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((15 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (18 : ℝ) * (f (j + 1) - f j))) =
      (15 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (18 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0670_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
