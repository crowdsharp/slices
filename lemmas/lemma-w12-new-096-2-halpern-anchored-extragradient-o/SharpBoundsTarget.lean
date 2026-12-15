import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-096-2-halpern-anchored-extragradient-o`) feeding `summit-w12-halpern-anchored-extragradient-optimal-minimax-frontier` (Yoon–Ryu Optimal Anchored Extragradient O(1/k²) Operator-Norm Constant Frontier):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 30/9) -/
def w12_new_096_2_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((30 : ℝ) / (9 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((30 : ℝ) / (18 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_new_096_2_spec := by
  intro d x y z
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
