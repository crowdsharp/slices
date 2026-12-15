import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-134-1-wavelet-besov-nonlinear-n-term-a`) feeding `summit-w10-wavelet-besov-nonlinear-n-term-approximation-frontier` (DeVore Nonlinear m-Term Wavelet & Neural Besov Approximation Rate Frontier):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 15, Offset 2) -/
def w10_new_134_1_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (15 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (4 : ℝ))) =
      (15 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (4 : ℝ) * (u N - u 0))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_new_134_1_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
