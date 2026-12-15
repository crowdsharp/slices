import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1157-w16-hamming-q2-t3-mid`) feeding `summit-w16-hamming-q2-t3-mid` (2-ary Hamming Ball V_2(n, 3) Mid-Scale Envelope Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (40, 28)) -/
def w11_s0c_1157_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((40 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((28 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((40 : ℝ) * a₁ i) ^ 2 / ((28 : ℝ) * b₁ i) + ((40 : ℝ) * a₂ i) ^ 2 / ((28 : ℝ) * b₂ i)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_1157_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h₁, h₂⟩ := h i
  have hb₁ : 0 < (28 : ℝ) * b₁ i := by linarith only [h₁]
  have hb₂ : 0 < (28 : ℝ) * b₂ i := by linarith only [h₂]
  have hb : 0 < (28 : ℝ) * (b₁ i + b₂ i) := by linarith only [h₁, h₂]
  rw [div_add_div _ _ hb₁.ne' hb₂.ne']
  apply (div_le_div_iff₀ hb (mul_pos hb₁ hb₂)).2
  nlinarith only [sq_nonneg (a₁ i * b₂ i - a₂ i * b₁ i)]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
