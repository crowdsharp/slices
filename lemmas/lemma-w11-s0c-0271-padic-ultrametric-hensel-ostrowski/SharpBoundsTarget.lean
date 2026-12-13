import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0271-padic-ultrametric-hensel-ostrowski`) feeding `summit-padic-ultrametric-hensel-ostrowski` (p-Adic Analysis Summit (Ultrametric Valuation, Hensel Lifting & Ostrowski Product)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 14, Base m = 8) -/
def w11_s0c_0271_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((14 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (8 : ℝ) * (A (j + 1) - A j))) =
      (14 : ℝ) * (A N * B N - A 0 * B 0) + (8 : ℝ) * (A N - A 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0271_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
