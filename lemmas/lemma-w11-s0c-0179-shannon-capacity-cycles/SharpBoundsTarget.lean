import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0179-shannon-capacity-cycles`) feeding `summit-shannon-capacity-cycles` (Shannon Capacity of Odd Cycles: Θ(C₅) = √5 & Θ(C₇)):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (8, 6)) -/
def w11_s0c_0179_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((8 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((6 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((8 : ℝ) * a₁ i) ^ 2 / ((6 : ℝ) * b₁ i) + ((8 : ℝ) * a₂ i) ^ 2 / ((6 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0179_spec := by
  intro n a₁ a₂ b₁ b₂ hb
  apply Finset.sum_le_sum
  intro i hi
  have h₁ := (hb i).1
  have h₂ := (hb i).2
  have hs : 0 < b₁ i+b₂ i := add_pos h₁ h₂
  have h :
      ((8:ℝ)*a₁ i)^2/(6*b₁ i)+((8:ℝ)*a₂ i)^2/(6*b₂ i)
        - ((8:ℝ)*(a₁ i+a₂ i))^2/(6*(b₁ i+b₂ i))
      = 64*(a₁ i*b₂ i-a₂ i*b₁ i)^2/(6*b₁ i*b₂ i*(b₁ i+b₂ i)) := by
    field_simp
    <;> ring
  have hp : 0 < 6*b₁ i*b₂ i*(b₁ i+b₂ i) := by positivity
  linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (sq_nonneg (a₁ i*b₂ i-a₂ i*b₁ i))) hp.le]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
