import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0246_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0246_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0246-randomized-verification-pcp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0246-randomized-verification-pcp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0246-randomized-verification-pcp`) feeding `summit-randomized-verification-pcp` (Randomized Verification & PCP Soundness Summit (Freivalds, Schwartz–Zippel & Håstad)):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (32, 7)) -/
def w11_s0c_0246_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((32 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((7 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((32 : ℝ) * a₁ i) ^ 2 / ((7 : ℝ) * b₁ i) + ((32 : ℝ) * a₂ i) ^ 2 / ((7 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0246_spec := by
  intro n a₁ a₂ b₁ b₂ hb
  apply Finset.sum_le_sum
  intro i _
  have h₁ := (hb i).1
  have h₂ := (hb i).2
  have hd : 0 < b₁ i + b₂ i := add_pos h₁ h₂
  field_simp [h₁.ne', h₂.ne', hd.ne']
  nlinarith only [sq_nonneg (a₁ i * b₂ i - a₂ i * b₁ i)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
