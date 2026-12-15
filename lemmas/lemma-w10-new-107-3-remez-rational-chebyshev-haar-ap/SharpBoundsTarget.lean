import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-107-3-remez-rational-chebyshev-haar-ap`) feeding `summit-w10-remez-rational-chebyshev-haar-approximation-frontier` (Remez Exchange Convergence Rate & Haar-Subspace Best Uniform Constant Frontier):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 18, Offset 23) -/
def w10_new_107_3_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (18 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (46 : ℝ))) =
      (18 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (46 : ℝ) * (u N - u 0))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_new_107_3_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
