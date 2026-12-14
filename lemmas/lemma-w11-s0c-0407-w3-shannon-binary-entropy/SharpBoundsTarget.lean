import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0407_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0407_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0407-w3-shannon-binary-entropy`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0407-w3-shannon-binary-entropy/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0407-w3-shannon-binary-entropy`) feeding `summit-w3-shannon-binary-entropy` (Shannon Binary Entropy H₂(p) Exact Rational Checkpoints Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (21, 11)) -/
def w11_s0c_0407_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((21 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((11 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((21 : ℝ) * a₁ i) ^ 2 / ((11 : ℝ) * b₁ i) + ((21 : ℝ) * a₂ i) ^ 2 / ((11 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0407_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hx,hy⟩ := h i
  have hxy : 0 < b₁ i+b₂ i := add_pos hx hy
  have eq :
      (((21 : ℝ) * a₁ i)^2 / ((11 : ℝ) * b₁ i) +
        ((21 : ℝ) * a₂ i)^2 / ((11 : ℝ) * b₂ i)) -
        ((21 : ℝ) * (a₁ i+a₂ i))^2 / ((11 : ℝ) * (b₁ i+b₂ i)) =
      ((21 : ℝ) * (a₁ i*b₂ i-a₂ i*b₁ i))^2 / ((11 : ℝ)*b₁ i*b₂ i*(b₁ i+b₂ i)) := by
    field_simp [hx.ne',hy.ne',hxy.ne'] <;> ring
  apply sub_nonneg.mp
  rw [eq]
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
