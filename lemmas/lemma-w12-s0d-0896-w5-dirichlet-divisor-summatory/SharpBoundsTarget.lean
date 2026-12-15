import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0896-w5-dirichlet-divisor-summatory`) feeding `summit-w5-dirichlet-divisor-summatory` (Dirichlet Divisor Summatory Function D(N) = ∑_{n≤N} d(n) Summit):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (36, 23)) -/
def w12_s0d_0896_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((36 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (23 : ℝ) * (f (j + 1) - f j))) =
      (36 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (23 : ℝ) * (f N - f 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_0896_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
