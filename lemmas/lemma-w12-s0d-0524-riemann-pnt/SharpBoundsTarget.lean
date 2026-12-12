import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0524-riemann-pnt`) feeding `summit-riemann-pnt` (Riemann Hypothesis & Explicit PNT):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (33, 14)) -/
def w12_s0d_0524_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((33 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (14 : ℝ) * (f (j + 1) - f j))) =
      (33 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (14 : ℝ) * (f N - f 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_0524_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.succ_eq_add_one, Nat.add_assoc]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
