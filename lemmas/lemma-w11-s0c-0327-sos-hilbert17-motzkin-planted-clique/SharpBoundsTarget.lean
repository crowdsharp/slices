import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0327-sos-hilbert17-motzkin-planted-clique`) feeding `summit-sos-hilbert17-motzkin-planted-clique` (Sum-of-Squares (SOS), Hilbert's 17th Problem, Motzkin & Planted Clique Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (27, 9)) -/
def w11_s0c_0327_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((27 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((9 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((27 : ℝ) * a₁ i) ^ 2 / ((9 : ℝ) * b₁ i) + ((27 : ℝ) * a₂ i) ^ 2 / ((9 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0327_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i hi
  have h₁ := (h i).1
  have h₂ := (h i).2
  have h₃ : 0 < b₁ i+b₂ i := add_pos h₁ h₂
  have hpos : 0 ≤ (81 : ℝ) * (a₁ i*b₂ i-a₂ i*b₁ i)^2 /
      (b₁ i*b₂ i*(b₁ i+b₂ i)) := by positivity
  have rhs :
      ((27 : ℝ)*a₁ i)^2/(9*b₁ i)+((27 : ℝ)*a₂ i)^2/(9*b₂ i) -
        ((27 : ℝ)*(a₁ i+a₂ i))^2/(9*(b₁ i+b₂ i)) =
      (81 : ℝ)*(a₁ i*b₂ i-a₂ i*b₁ i)^2/(b₁ i*b₂ i*(b₁ i+b₂ i)) := by
    field_simp [h₁.ne',h₂.ne',h₃.ne']
    <;> ring
  exact sub_nonneg.mp (rhs.symm ▸ hpos)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
