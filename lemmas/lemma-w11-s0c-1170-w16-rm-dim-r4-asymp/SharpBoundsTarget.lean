import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1170-w16-rm-dim-r4-asymp`) feeding `summit-w16-rm-dim-r4-asymp` (Reed–Muller RM(4, m) Asymptotic Horizon Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (10, 29)) -/
def w11_s0c_1170_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((10 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((29 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((10 : ℝ) * a₁ i) ^ 2 / ((29 : ℝ) * b₁ i) + ((10 : ℝ) * a₂ i) ^ 2 / ((29 : ℝ) * b₂ i)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas



theorem target_lemma : w11_s0c_1170_spec := by
  intro n a1 a2 b1 b2 h
  apply Finset.sum_le_sum
  intro i _
  let aa : Fin 2 → ℝ := ![10*a1 i,10*a2 i]
  let bb : Fin 2 → ℝ := ![29*b1 i,29*b2 i]
  have hp (j : Fin 2) (_ : j ∈ Finset.univ) : 0 < bb j := by
    have hscale : 0 < (29 : ℝ) := Nat.cast_pos.mpr (by decide : 0 < (29 : ℕ))
    fin_cases j
    · exact mul_pos hscale (h i).1
    · exact mul_pos hscale (h i).2
  simpa only [aa,bb,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,← mul_add] using
    Finset.sq_sum_div_le_sum_sq_div Finset.univ aa hp



end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
