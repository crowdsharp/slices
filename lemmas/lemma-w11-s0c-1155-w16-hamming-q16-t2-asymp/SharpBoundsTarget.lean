import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1155-w16-hamming-q16-t2-asymp`) feeding `summit-w16-hamming-q16-t2-asymp` (16-ary Hamming Ball V_16(n, 2) Asymptotic Horizon Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (38, 28)) -/
def w11_s0c_1155_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((38 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((28 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((38 : ℝ) * a₁ i) ^ 2 / ((28 : ℝ) * b₁ i) + ((38 : ℝ) * a₂ i) ^ 2 / ((28 : ℝ) * b₂ i)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas


theorem target_lemma : w11_s0c_1155_spec := by
  intro n a1 a2 b1 b2 h
  apply Finset.sum_le_sum
  intro i _
  let aa : Fin 2 → ℝ := ![38*a1 i,38*a2 i]
  let bb : Fin 2 → ℝ := ![28*b1 i,28*b2 i]
  have hp (j : Fin 2) (_ : j ∈ Finset.univ) : 0 < bb j := by
    have hscale : 0 < (28 : ℝ) := Nat.cast_pos.mpr (by decide : 0 < (28 : ℕ))
    fin_cases j
    · exact mul_pos hscale (h i).1
    · exact mul_pos hscale (h i).2
  simpa only [aa,bb,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,← mul_add] using
    Finset.sq_sum_div_le_sum_sq_div Finset.univ aa hp


end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
