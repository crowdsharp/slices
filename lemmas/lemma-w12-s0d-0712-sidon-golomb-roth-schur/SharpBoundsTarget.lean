import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0712-sidon-golomb-roth-schur`) feeding `summit-sidon-golomb-roth-schur` (Sidon Sets, Golomb Rulers, Roth 3-AP & Schur Partitions Summit):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (16, 19)) -/
def w12_s0d_0712_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((16 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (19 : ℝ) * (f (j + 1) - f j))) =
      (16 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (19 : ℝ) * (f N - f 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_0712_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
