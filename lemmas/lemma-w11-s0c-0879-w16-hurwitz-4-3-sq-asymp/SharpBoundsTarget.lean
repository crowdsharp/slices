import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0879-w16-hurwitz-4-3-sq-asymp`) feeding `summit-w16-hurwitz-4-3-sq-asymp` (Hurwitz ζ(2, 3/4) Partial Sums Asymptotic Horizon Summit):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 20, Base m = 22) -/
def w11_s0c_0879_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((20 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (22 : ℝ) * (A (j + 1) - A j))) =
      (20 : ℝ) * (A N * B N - A 0 * B 0) + (22 : ℝ) * (A N - A 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0879_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
