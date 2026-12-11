/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_cramer_rao_score_centering_identity/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Score Zero-Mean Centering Identity (∑ dp_x = 0 ⟹ ∑ (T_x − μ) dp_x = ∑ T_x dp_x) (`lemma-cramer-rao-score-centering-identity`): Proves that because probability normalization ∑_x p_θ(x) = 1 differentiates to ∑_x ∂_θ p_θ(x) = 0, subtracting any constant mean μ from T(x) leaves the derivative g'(θ) = ∑_x T(x) ∂_θ p_θ(x) unchanged. -/
def lemma_cramer_rao_score_centering_identity_spec : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (dp T : Ω → ℝ) (mu : ℝ),
    (∑ x : Ω, dp x = 0) →
    (∑ x : Ω, (T x - mu) * dp x) = (∑ x : Ω, T x * dp x)

private theorem center_score {Ω : Type} [Fintype Ω] (dp T : Ω → ℝ) (mu : ℝ)
    (hd : ∑ x : Ω, dp x = 0) :
    (∑ x : Ω, (T x-mu)*dp x) = ∑ x : Ω, T x*dp x := by
  simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hd,mul_zero,sub_zero]

theorem target_lemma : lemma_cramer_rao_score_centering_identity_spec := center_score

#print axioms target_lemma

end CrowdSharp.Lemmas
