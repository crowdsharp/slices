import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0178-constant-weight-designs`) feeding `summit-constant-weight-designs` (Constant-Weight Codes & Steiner Systems A(n, d, w)):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (7, 6)) -/
def w11_s0c_0178_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((7 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((6 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((7 : ℝ) * a₁ i) ^ 2 / ((6 : ℝ) * b₁ i) + ((7 : ℝ) * a₂ i) ^ 2 / ((6 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0178_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i hi
  have hb₁ : 0 < 6*b₁ i := by linarith [(h i).1]
  have hb₂ : 0 < 6*b₂ i := by linarith [(h i).2]
  have hsum : 0 < 6*(b₁ i+b₂ i) := by linarith
  have hbs : 0 < b₁ i + b₂ i := add_pos (h i).1 (h i).2
  apply sub_nonneg.mp
  calc
    _ = (7*a₁ i*(6*b₂ i) - 7*a₂ i*(6*b₁ i))^2 /
        ((6*b₁ i)*(6*b₂ i)*(6*(b₁ i+b₂ i))) := by
      field_simp [(h i).1.ne', (h i).2.ne', hbs.ne']
      <;> ring
    _ ≥ 0 := div_nonneg (sq_nonneg _) (by positivity)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
