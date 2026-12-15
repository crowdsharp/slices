import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1144-erdos-planar-distinct-distances-sqrt`) feeding `summit-erdos-planar-distinct-distances-sqrt-log` (Erdős Planar Distinct Distances Exact Log-Exponent Conjecture (#89, |Δ(P)| ≫ n / √(log n))):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 38, Offset 6) -/
def w10_s0b_1144_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (38 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (12 : ℝ))) =
      (38 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (12 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1144_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma
end CrowdSharp.Lemmas
