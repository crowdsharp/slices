import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1143_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1143_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1143-wegner-planar-square-coloring`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1143-wegner-planar-square-coloring/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1143-wegner-planar-square-coloring`) feeding `summit-wegner-planar-square-coloring` (Wegner's Planar Graph Square Coloring Conjecture (χ(G²) Upper Bound)):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 37/6) -/
def w10_s0b_1143_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((37 : ℝ) / (6 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((74 : ℝ) / (6 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_1143_spec := by
  unfold w10_s0b_1143_spec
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
