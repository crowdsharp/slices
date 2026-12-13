import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_119_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_119_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-119-1-sparse-pca-berthet-rigollet-comp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-119-1-sparse-pca-berthet-rigollet-comp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-119-1-sparse-pca-berthet-rigollet-comp`) feeding `summit-w11-sparse-pca-berthet-rigollet-computational-gap-frontier` (Statistical-to-Computational Planted Clique Gap in Sparse PCA Constant Frontier):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (21, 18)) -/
def w11_new_119_1_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((21 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((18 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((21 : ℝ) * a₁ i) ^ 2 / ((18 : ℝ) * b₁ i) + ((21 : ℝ) * a₂ i) ^ 2 / ((18 : ℝ) * b₂ i)))

theorem target_lemma : w11_new_119_1_spec := by
  intro n a b p q h
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hp,hq⟩ := h i
  have hsum := add_pos hp hq
  field_simp [hp.ne', hq.ne', hsum.ne']
  nlinarith only [sq_nonneg (a i*q i-b i*p i)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
