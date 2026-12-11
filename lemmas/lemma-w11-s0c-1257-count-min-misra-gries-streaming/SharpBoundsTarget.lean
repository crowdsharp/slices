/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1257_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1257_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1257-count-min-misra-gries-streaming`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1257-count-min-misra-gries-streaming/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1257-count-min-misra-gries-streaming`) feeding `summit-count-min-misra-gries-streaming` (Count-Min Sketch & Misra–Gries Streaming Heavy-Hitter Guarantees):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (11, 2)) -/
def w11_s0c_1257_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((11 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((2 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((11 : ℝ) * a₁ i) ^ 2 / ((2 : ℝ) * b₁ i) + ((11 : ℝ) * a₂ i) ^ 2 / ((2 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_1257_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h₁,h₂⟩ := h i
  let a := a₁ i
  let b := a₂ i
  let c := b₁ i
  let d := b₂ i
  change (11*(a+b))^2/(2*(c+d)) ≤ (11*a)^2/(2*c)+(11*b)^2/(2*d)
  have hc : 0 < c := h₁
  have hd : 0 < d := h₂
  have hdiff : (11*a)^2/(2*c)+(11*b)^2/(2*d)-(11*(a+b))^2/(2*(c+d)) =
      121*(a*d-b*c)^2/(2*c*d*(c+d)) := by
    have hcd : c+d ≠ 0 := ne_of_gt (add_pos hc hd)
    field_simp
    ring
  have hn : 0 ≤ 121*(a*d-b*c)^2/(2*c*d*(c+d)) := by positivity
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
