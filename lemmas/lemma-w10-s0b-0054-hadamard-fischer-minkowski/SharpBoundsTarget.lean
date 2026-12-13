import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0054-hadamard-fischer-minkowski`) feeding `summit-hadamard-fischer-minkowski` (Hadamard–Fischer, Schur Product & Minkowski Determinant Bounds):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 14, Offset 3) -/
def w10_s0b_0054_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (14 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (6 : ℝ))) =
      (14 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (6 : ℝ) * (u N - u 0))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0054_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
