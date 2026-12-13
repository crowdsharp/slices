import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0947-w7-chebyshev-psi-checkpoints`) feeding `summit-w7-chebyshev-psi-checkpoints` (Chebyshev Second Function ψ(N) = ∑_{n≤N} Λ(n) Checkpoints Summit):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (5, 25)) -/
def w12_s0d_0947_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((5 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (25 : ℝ) * (f (j + 1) - f j))) =
      (5 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (25 : ℝ) * (f N - f 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_0947_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
