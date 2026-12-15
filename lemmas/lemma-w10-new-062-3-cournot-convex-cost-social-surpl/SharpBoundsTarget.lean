import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_062_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_062_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-062-3-cournot-convex-cost-social-surpl`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-062-3-cournot-convex-cost-social-surpl/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-062-3-cournot-convex-cost-social-surpl`) feeding `summit-w10-cournot-convex-cost-social-surplus-n3` (Symmetric 3-Firm Quadratic-Cost Cournot Market Social-Surplus Ceiling Theorem):
    Firm Non-Expansiveness & Proximal Resolvent Energy Identity (Step Ratio 6/20) -/
def w10_new_062_3_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (u i + ((6 : ℝ) / (20 : ℝ)) * v i) ^ 2) - (∑ i : Fin d, (u i) ^ 2) -
      (((6 : ℝ) / (20 : ℝ)) ^ 2) * (∑ i : Fin d, (v i) ^ 2) =
      ((12 : ℝ) / (20 : ℝ)) * (∑ i : Fin d, u i * v i)

theorem target_lemma : w10_new_062_3_spec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
