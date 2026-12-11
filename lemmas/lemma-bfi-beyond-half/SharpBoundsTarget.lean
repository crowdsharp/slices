/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-bfi-beyond-half/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- BFI bilinear dispersion Cauchy–Schwarz step reducing well-factorable AP errors over q = r s to diagonal + off-diagonal Kloosterman correlations. -/
def bfi_dispersion_cauchy_spec : Prop :=
  ∀ (R S : Finset ℕ) (α β : ℕ → ℝ) (err : ℕ → ℝ),
    (∑ r ∈ R, ∑ s ∈ S, α r * β s * err (r * s)) ^ 2 ≤
      (∑ r ∈ R, (α r) ^ 2) * ∑ r ∈ R, (∑ s ∈ S, β s * err (r * s)) ^ 2

theorem target_lemma : bfi_dispersion_cauchy_spec := by
  intro R S α β err
  convert Finset.sum_mul_sq_le_sq_mul_sq R α (fun r => ∑ s ∈ S, β s * err (r * s)) using 2
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  simp only [mul_assoc]

#print axioms target_lemma

end CrowdSharp.Lemmas
