import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0228_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0228_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0228-wegner-planar-square-coloring`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0228-wegner-planar-square-coloring/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0228-wegner-planar-square-coloring`) feeding `summit-wegner-planar-square-coloring` (Wegner's Planar Graph Square Coloring Conjecture (χ(G²) Upper Bound)):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 24/7) -/
def w12_s0d_0228_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((24 : ℝ) / (7 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((48 : ℝ) / (7 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0228_spec := by
  unfold w12_s0d_0228_spec
  intro n x
  have sq (a b : ℝ) : (a-b)^2 = a^2+b^2-2*a*b := by ring
  simp only [sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
