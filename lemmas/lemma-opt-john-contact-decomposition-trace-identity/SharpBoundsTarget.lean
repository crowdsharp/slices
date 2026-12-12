/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-john-contact-decomposition-trace-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-john-contact-decomposition-trace-identity/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Fin

/- @donor: contact-frame-sum-of-weights | Weighted unit vectors have total weight equal to the trace of their second-moment matrix. -/
section CrowdSharpDonor

theorem contact_frame_trace {ι : Type*} {d : ℕ} (s : Finset ι)
    (c : ι → ℝ) (u : ι → Fin d → ℝ)
    (hunit : ∀ i ∈ s, (∑ a, (u i a)^2) = 1)
    (hdiag : ∀ a, (∑ i ∈ s, c i * (u i a)^2) = 1) :
    (∑ i ∈ s, c i) = (d : ℝ) := by
  calc
    (∑ i ∈ s, c i) = ∑ i ∈ s, ∑ a, c i * (u i a)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum, hunit i hi, mul_one]
    _ = ∑ a, ∑ i ∈ s, c i * (u i a)^2 := Finset.sum_comm
    _ = (d : ℝ) := by simp [hdiag]

example (c : Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ)
    (hunit : ∀ i, (∑ a, (u i a)^2) = 1)
    (hdiag : ∀ a, (∑ i, c i * (u i a)^2) = 1) :
    (∑ i, c i) = 3 :=
  contact_frame_trace Finset.univ c u (fun i _ => hunit i) hdiag

end CrowdSharpDonor
/- @end_donor -/

/-!
# Fritz John's Contact-Point Identity I_d = ∑ c_i u_i u_i^T Trace Invariant (∑ c_i = tr(I_d) = d When |u_i|₂ = 1!)
CrowdSharp Stage 0 structural lemma `lemma-opt-john-contact-decomposition-trace-identity` feeding `summit-john-maximal-volume-ellipsoid`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-john-contact-decomposition-trace-identity`. -/
def lemma_statement : Prop :=
  ∀ c1 c2 c3 : ℝ, c1 * 1 + c2 * 1 + c3 * 1 = 3 → c1 + c2 + c3 = 3

theorem target_lemma : lemma_statement := by
  intro c1 c2 c3 h
  simpa only [mul_one] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
