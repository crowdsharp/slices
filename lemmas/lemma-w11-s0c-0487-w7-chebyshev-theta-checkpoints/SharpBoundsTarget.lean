import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0487-w7-chebyshev-theta-checkpoints`) feeding `summit-w7-chebyshev-theta-checkpoints` (Chebyshev First Function ϑ(N) = ∑_{p≤N} ln p Checkpoints Summit):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 15, Base m = 13) -/
def w11_s0c_0487_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((15 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (13 : ℝ) * (A (j + 1) - A j))) =
      (15 : ℝ) * (A N * B N - A 0 * B 0) + (13 : ℝ) * (A N - A 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

theorem target_lemma : w11_s0c_0487_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
