import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1101-densest-regular-tetrahedron-packing`) feeding `summit-densest-regular-tetrahedron-packing` (3D Congruent Regular Tetrahedron Optimal Packing-Density Problem (Beat Chen–Engel–Glotzer 4000/4671 ≈ 0.856347?)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 36, Offset 5) -/
def w10_s0b_1101_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (36 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (10 : ℝ))) =
      (36 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (10 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1101_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma
end CrowdSharp.Lemmas
