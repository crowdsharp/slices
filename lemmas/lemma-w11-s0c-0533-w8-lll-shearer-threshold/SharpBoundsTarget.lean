import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0533_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0533_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0533-w8-lll-shearer-threshold`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0533-w8-lll-shearer-threshold/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0533-w8-lll-shearer-threshold`) feeding `summit-w8-lll-shearer-threshold` (Shearer–Lovász Local Lemma Critical Threshold (d-1)^{d-1}/d^d Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (18, 14)) -/
def w11_s0c_0533_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((18 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((14 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((18 : ℝ) * a₁ i) ^ 2 / ((14 : ℝ) * b₁ i) + ((18 : ℝ) * a₂ i) ^ 2 / ((14 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0533_spec := by
  intro n a z b w h
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hb,hw⟩ := h i
  have hbw : 0 < 14 * (b i+w i) := by positivity
  apply (div_le_iff₀ hbw).2
  field_simp
  nlinarith [sq_nonneg (a i * w i - z i * b i)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
