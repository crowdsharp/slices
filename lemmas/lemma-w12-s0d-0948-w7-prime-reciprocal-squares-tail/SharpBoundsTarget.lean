import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0948-w7-prime-reciprocal-squares-tail`) feeding `summit-w7-prime-reciprocal-squares-tail` (Mertens First Theorem ∑_{p≤N} (ln p)/p Checkpoints Summit):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (6, 25)) -/
def w12_s0d_0948_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((6 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (25 : ℝ) * (f (j + 1) - f j))) =
      (6 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (25 : ℝ) * (f N - f 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_0948_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
