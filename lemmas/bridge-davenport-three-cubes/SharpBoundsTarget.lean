/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-davenport-three-cubes/ -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

namespace CrowdSharp.Lemmas

/-- Cauchy–Schwarz support lower bound: (∑ r(n))² ≤ |supp(r)| * ∑ r(n)² for any finite nonnegative count r. -/
def bridge_cauchy_support_spec : Prop :=
  ∀ (S : Finset ℕ) (r : ℕ → ℝ),
    (∀ n ∈ S, 0 ≤ r n) →
    (∑ n ∈ S, r n) ^ 2 ≤ ((S.filter (fun n => r n ≠ 0)).card : ℝ) * ∑ n ∈ S, (r n) ^ 2

theorem target_lemma : bridge_cauchy_support_spec := by
  classical
  intro S r _
  let T := S.filter (fun n => r n ≠ 0)
  have hs : ∑ n ∈ S, r n = ∑ n ∈ T, r n := by simp only [T, Finset.sum_filter_ne_zero]
  have hs₂ : ∑ n ∈ S, r n ^ 2 = ∑ n ∈ T, r n ^ 2 := by
    rw [← Finset.sum_filter_ne_zero]
    congr 1
    ext n
    simp [T]
  rw [hs, hs₂]
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) r

#print axioms target_lemma

end CrowdSharp.Lemmas
