import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1102-kneser-poulsen-unequal-radii`) feeding `summit-kneser-poulsen-unequal-radii` (Kneser–Poulsen Contracting Euclidean Ball-Union Volume Conjecture (d ≥ 3)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 37, Offset 5) -/
def w10_s0b_1102_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (37 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (10 : ℝ))) =
      (37 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (10 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1102_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma
end CrowdSharp.Lemmas
