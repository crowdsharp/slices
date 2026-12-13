import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-052-1-rockafellar-proximal-resolvent-r`) feeding `summit-w12-rockafellar-proximal-resolvent-rate-k2` (Rockafellar All-d Proximal-Point Resolvent Squared Contraction Theorem (Step Gain γμ = 2)):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 20/6) -/
def w12_new_052_1_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((20 : ℝ) / (6 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((20 : ℝ) / (12 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_new_052_1_spec := by
  intro d x y z
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
