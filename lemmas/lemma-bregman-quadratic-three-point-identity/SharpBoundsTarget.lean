import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bregman_quadratic_three_point_identity/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Exact Bregman Three-Point Identity for Weighted Quadratic Potentials ((y − x)ᵀ W (z − y) = D_W(z,x) − D_W(z,y) − D_W(y,x)) (`lemma-bregman-quadratic-three-point-identity`): Verifies the generalized law-of-cosines Bregman three-point identity across all diagonally weighted inner-product spaces. -/
def lemma_bregman_quadratic_three_point_identity_spec : Prop :=
  ∀ (d : ℕ) (w x y z : Fin d → ℝ),
    (∑ i : Fin d, w i * (y i - x i) * (z i - y i)) =
      ((1 / 2 : ℝ) * ∑ i : Fin d, w i * ((z i - x i) ^ 2)) -
      ((1 / 2 : ℝ) * ∑ i : Fin d, w i * ((z i - y i) ^ 2)) -
      ((1 / 2 : ℝ) * ∑ i : Fin d, w i * ((y i - x i) ^ 2))

theorem target_lemma : lemma_bregman_quadratic_three_point_identity_spec := by
  intro d w x y z
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
