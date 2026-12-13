import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0946-w7-chebyshev-theta-checkpoints`) feeding `summit-w7-chebyshev-theta-checkpoints` (Chebyshev First Function ϑ(N) = ∑_{p≤N} ln p Checkpoints Summit):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (4, 25)) -/
def w12_s0d_0946_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((4 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (25 : ℝ) * (f (j + 1) - f j))) =
      (4 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (25 : ℝ) * (f N - f 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

theorem target_lemma : w12_s0d_0946_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
