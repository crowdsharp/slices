import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0923-w6-lagrange-four-square-summatory`) feeding `summit-w6-lagrange-four-square-summatory` (Four-Square Summatory R₄(N) = ∑_{n≤N} r₄(n) ~ (π²/2)N² Summit):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (22, 24)) -/
def w12_s0d_0923_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((22 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (24 : ℝ) * (f (j + 1) - f j))) =
      (22 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (24 : ℝ) * (f N - f 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_0923_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
