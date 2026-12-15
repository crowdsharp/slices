import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-069-3-cournot-convex-cost-social-surpl`) feeding `summit-w10-cournot-convex-cost-social-surplus-n10` (Symmetric 10-Firm Quadratic-Cost Cournot Market Social-Surplus Ceiling Theorem):
    Firm Non-Expansiveness & Proximal Resolvent Energy Identity (Step Ratio 27/20) -/
def w10_new_069_3_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (u i + ((27 : ℝ) / (20 : ℝ)) * v i) ^ 2) - (∑ i : Fin d, (u i) ^ 2) -
      (((27 : ℝ) / (20 : ℝ)) ^ 2) * (∑ i : Fin d, (v i) ^ 2) =
      ((54 : ℝ) / (20 : ℝ)) * (∑ i : Fin d, u i * v i)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_new_069_3_spec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
