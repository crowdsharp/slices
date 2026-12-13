import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1149-casas-alvero-polynomial-derivatives`) feeding `summit-casas-alvero-polynomial-derivatives` (Casas–Alvero Polynomial Derivative Common-Root Conjecture):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 2, Offset 7) -/
def w10_s0b_1149_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (2 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (14 : ℝ))) =
      (2 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (14 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1149_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma
end CrowdSharp.Lemmas
