import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_042_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_042_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-042-2-frank-wolfe-all-horizon-primal-g`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-042-2-frank-wolfe-all-horizon-primal-g/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-042-2-frank-wolfe-all-horizon-primal-g`) feeding `summit-w12-frank-wolfe-all-horizon-primal-gap-l2` (Frank–Wolfe All-Horizon Conditional-Gradient Primal-Gap Telescoping Theorem (Curvature C_f = 2)):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 32/5) -/
def w12_new_042_2_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((32 : ℝ) / (5 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((32 : ℝ) / (10 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

theorem target_lemma : w12_new_042_2_spec := by
  intro d x y z
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
