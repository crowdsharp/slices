import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0464-w6-lagrange-four-square-summatory`) feeding `summit-w6-lagrange-four-square-summatory` (Four-Square Summatory R₄(N) = ∑_{n≤N} r₄(n) ~ (π²/2)N² Summit):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 35, Base m = 12) -/
def w11_s0c_0464_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((35 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (12 : ℝ) * (A (j + 1) - A j))) =
      (35 : ℝ) * (A N * B N - A 0 * B 0) + (12 : ℝ) * (A N - A 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0464_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
