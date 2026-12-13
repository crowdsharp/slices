import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0489-w7-prime-reciprocal-squares-tail`) feeding `summit-w7-prime-reciprocal-squares-tail` (Mertens First Theorem ∑_{p≤N} (ln p)/p Checkpoints Summit):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 17, Base m = 13) -/
def w11_s0c_0489_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((17 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (13 : ℝ) * (A (j + 1) - A j))) =
      (17 : ℝ) * (A N * B N - A 0 * B 0) + (13 : ℝ) * (A N - A 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0489_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
