import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_113_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_113_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-113-1-vajda-gilardoni-pinsker-higher-o`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-113-1-vajda-gilardoni-pinsker-higher-o/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-113-1-vajda-gilardoni-pinsker-higher-o`) feeding `summit-w11-vajda-gilardoni-pinsker-higher-order-kl-frontier` (Optimal Higher-Order L¹-to-KL & Symmetric Jensen–Shannon Constant Frontier):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (3, 18)) -/
def w11_new_113_1_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((3 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((18 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((3 : ℝ) * a₁ i) ^ 2 / ((18 : ℝ) * b₁ i) + ((3 : ℝ) * a₂ i) ^ 2 / ((18 : ℝ) * b₂ i)))

theorem target_lemma : w11_new_113_1_spec := by
  intro n a1 a2 b1 b2 h
  apply Finset.sum_le_sum
  intro i _
  let aa : Fin 2 → ℝ := ![3*a1 i,3*a2 i]
  let bb : Fin 2 → ℝ := ![18*b1 i,18*b2 i]
  have hp (j : Fin 2) (_ : j ∈ Finset.univ) : 0 < bb j := by
    have hscale : 0 < (18 : ℝ) := Nat.cast_pos.mpr (by decide : 0 < (18 : ℕ))
    fin_cases j
    · exact mul_pos hscale (h i).1
    · exact mul_pos hscale (h i).2
  simpa only [aa,bb,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,← mul_add] using
    Finset.sq_sum_div_le_sum_sq_div Finset.univ aa hp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
