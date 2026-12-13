import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-095-1-nonconvex-saddle-escape-perturbed-`) feeding `summit-w9-nonconvex-saddle-escape-perturbed-gd-frontier` (Strict-Saddle Escape & Second-Order Stationary Convergence Rate Frontier):
    Euclidean Bregman Three-Point & Strong-Convexity Polarization Identity (Modulus μ = 30/6) -/
def w9_new_095_1_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((30 : ℝ) / (6 : ℝ)) * ((∑ i : Fin d, (x i - z i) ^ 2) - (∑ i : Fin d, (x i - y i) ^ 2) - (∑ i : Fin d, (y i - z i) ^ 2)) =
      ((60 : ℝ) / (6 : ℝ)) * (∑ i : Fin d, (x i - y i) * (y i - z i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_new_095_1_spec := by
  intro d x y z
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
