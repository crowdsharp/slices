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

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0633-w12-harmonic-coupon-variance`) feeding `summit-w12-harmonic-coupon-variance` (Coupon Collector Variance Bound n² H_n^(2) Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (32, 16)) -/
def w11_s0c_0633_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((32 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((16 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((32 : ℝ) * a₁ i) ^ 2 / ((16 : ℝ) * b₁ i) + ((32 : ℝ) * a₂ i) ^ 2 / ((16 : ℝ) * b₂ i)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0633_spec := by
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
  change (32*(a+b))^2/(16*(u+v)) ≤ (32*a)^2/(16*u)+(32*b)^2/(16*v)
  apply sub_nonneg.mp
  have he : (32*a)^2/(16*u)+(32*b)^2/(16*v)-(32*(a+b))^2/(16*(u+v)) =
      (32*(a*v-b*u))^2/(16*u*v*(u+v)) := by
    field_simp [hu.ne',hv.ne',huv.ne']
    ring
  rw [he]
  positivity
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
