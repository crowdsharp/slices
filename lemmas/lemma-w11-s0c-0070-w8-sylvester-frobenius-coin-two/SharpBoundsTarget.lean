import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0070-w8-sylvester-frobenius-coin-two`) feeding `summit-w8-sylvester-frobenius-coin-two` (Sylvester's Two-Coin Frobenius Number Theorem (g(a, b) = ab − a − b for Coprime a, b ≥ 2)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 28, Base m = 3) -/
def w11_s0c_0070_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((28 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (3 : ℝ) * (A (j + 1) - A j))) =
      (28 : ℝ) * (A N * B N - A 0 * B 0) + (3 : ℝ) * (A N - A 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0070_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
