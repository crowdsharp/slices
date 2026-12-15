import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0358_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0358_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0358-w1-pcp-approximation-fine-grained`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0358-w1-pcp-approximation-fine-grained/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0358-w1-pcp-approximation-fine-grained`) feeding `summit-w1-pcp-approximation-fine-grained` (PCP Soundness, SDP Approximation Ratios & Matrix-Multiplication ω Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (15, 10)) -/
def w11_s0c_0358_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((15 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((10 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((15 : ℝ) * a₁ i) ^ 2 / ((10 : ℝ) * b₁ i) + ((15 : ℝ) * a₂ i) ^ 2 / ((10 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0358_spec := by
  intro n a1 a2 b1 b2 h
  apply Finset.sum_le_sum
  intro i _
  let aa : Fin 2 → ℝ := ![15*a1 i,15*a2 i]
  let bb : Fin 2 → ℝ := ![10*b1 i,10*b2 i]
  have hp (j : Fin 2) (_ : j ∈ Finset.univ) : 0 < bb j := by
    fin_cases j
    · exact mul_pos (by norm_num) (h i).1
    · exact mul_pos (by norm_num) (h i).2
  simpa only [aa,bb,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,← mul_add] using
    Finset.sq_sum_div_le_sum_sq_div Finset.univ aa hp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
