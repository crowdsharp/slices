import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0532-irrationality-zeta`) feeding `summit-irrationality-zeta` (Irrationality of zeta(5), mu(pi) & Lehmer's Problem):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (41, 14)) -/
def w12_s0d_0532_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((41 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (14 : ℝ) * (f (j + 1) - f j))) =
      (41 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (14 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0532_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
