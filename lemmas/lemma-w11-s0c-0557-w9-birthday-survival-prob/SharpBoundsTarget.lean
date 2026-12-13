import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0557-w9-birthday-survival-prob`) feeding `summit-w9-birthday-survival-prob` (Birthday Paradox Exact Survival Probability ∏(1 - i/365) Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (42, 14)) -/
def w11_s0c_0557_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((42 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((14 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((42 : ℝ) * a₁ i) ^ 2 / ((14 : ℝ) * b₁ i) + ((42 : ℝ) * a₂ i) ^ 2 / ((14 : ℝ) * b₂ i)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0557_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i _
  let a : ℝ := a₁ i
  let b : ℝ := a₂ i
  let u : ℝ := b₁ i
  let v : ℝ := b₂ i
  have hu : 0 < u := (h i).1
  have hv : 0 < v := (h i).2
  have huv := add_pos hu hv
  change (42*(a+b))^2/(14*(u+v)) ≤ (42*a)^2/(14*u)+(42*b)^2/(14*v)
  apply sub_nonneg.mp
  have he : (42*a)^2/(14*u)+(42*b)^2/(14*v)-(42*(a+b))^2/(14*(u+v)) =
      (42*(a*v-b*u))^2/(14*u*v*(u+v)) := by
    field_simp [hu.ne',hv.ne',huv.ne']
    ring
  rw [he]
  positivity
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
