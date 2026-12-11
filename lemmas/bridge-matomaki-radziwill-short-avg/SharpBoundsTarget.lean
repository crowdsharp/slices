import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-matomaki-radziwill-short-avg/ -/



namespace CrowdSharp.Lemmas

/-- Variance identity for short-interval averages around a global mean μ over any finite index set. -/
def bridge_short_avg_variance_spec : Prop :=
  ∀ (S : Finset ℕ) (a : ℕ → ℝ) (μ : ℝ), S.Nonempty →
    (∑ x ∈ S, (a x - μ) ^ 2) =
      (∑ x ∈ S, (a x) ^ 2) - 2 * μ * (∑ x ∈ S, a x) + (S.card : ℝ) * μ ^ 2

theorem target_lemma : bridge_short_avg_variance_spec := by
  intro S a μ _
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  congr 1
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
