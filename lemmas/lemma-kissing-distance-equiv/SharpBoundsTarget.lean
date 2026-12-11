import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_kissing_distance_equiv/ -/



namespace CrowdSharp.Lemmas

/-- Kissing Inner-Product ↔ Unit-Distance Equivalence on S^{d-1} -/
noncomputable def lemma_kissing_distance_equiv_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ k : Fin d, (u k) ^ 2) = 1 →
    (∑ k : Fin d, (v k) ^ 2) = 1 →
    ((∑ k : Fin d, u k * v k) ≤ (1 : ℝ) / 2 ↔ 1 ≤ ∑ k : Fin d, (u k - v k) ^ 2)

theorem target_lemma : lemma_kissing_distance_equiv_spec := by
  intro d u v hu hv
  have h : (∑ k : Fin d, (u k-v k)^2) =
      (∑ k : Fin d, (u k)^2) - 2*(∑ k : Fin d, u k*v k) + (∑ k : Fin d, (v k)^2) := by
    simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [h,hu,hv]
  constructor <;> intro h' <;> linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
