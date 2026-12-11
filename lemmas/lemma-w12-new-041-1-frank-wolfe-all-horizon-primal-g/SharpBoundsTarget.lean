/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_041_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_041_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-041-1-frank-wolfe-all-horizon-primal-g`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-041-1-frank-wolfe-all-horizon-primal-g/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-041-1-frank-wolfe-all-horizon-primal-g`) feeding `summit-w12-frank-wolfe-all-horizon-primal-gap-l1` (Frank–Wolfe All-Horizon Conditional-Gradient Primal-Gap Telescoping Theorem (Curvature C_f = 1)):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 28/5) -/
def w12_new_041_1_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((28 : ℝ) / (5 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((28 : ℝ) / (10 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

theorem target_lemma : w12_new_041_1_spec := by
  intro d x y z
  have hsum :
      (∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) -
        (∑ i : Fin d, (x i - z i) ^ 2) =
        ∑ i : Fin d, ((x i - y i) ^ 2 + (z i - y i) ^ 2 - (x i - z i) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
