import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-107-3-explicit-chebyshev-psi-theta-pri`) feeding `summit-w11-explicit-chebyshev-psi-theta-prime-power-bias-frontier` (Explicit All-x Chebyshev ψ(x) − θ(x) Secondary-Term Constant Frontier):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 30, Base m = 17) -/
def w11_new_107_3_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((30 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (17 : ℝ) * (A (j + 1) - A j))) =
      (30 : ℝ) * (A N * B N - A 0 * B 0) + (17 : ℝ) * (A N - A 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_new_107_3_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
