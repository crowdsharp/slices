import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b87_seth_to_ov_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b87_seth_to_ov_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b87-seth-to-ov`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b87-seth-to-ov/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Williams SETH-to-Orthogonal-Vectors Sparsification Reduction: Anchors fine-grained quadratic lower bounds for Edit Distance, LCS, and Diameter. -/
noncomputable def lemma_b87_seth_to_ov_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → Bool), ((∑ i : Fin d, if u i && v i then (1 : ℕ) else 0) = 0) ↔ (∀ i : Fin d, ¬ (u i = true ∧ v i = true))

theorem target_lemma : lemma_b87_seth_to_ov_spec := by
  intro d u v
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
