import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_loomis_whitney_slice_cs_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_loomis_whitney_slice_cs_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-loomis-whitney-slice-cs`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-loomis-whitney-slice-cs/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Loomis–Whitney Cauchy–Schwarz Fiber Bound -/
noncomputable def lemma_loomis_whitney_slice_cs_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∑ i : Fin n, a i * b i) ^ 2 ≤ (∑ i : Fin n, (a i) ^ 2) * (∑ i : Fin n, (b i) ^ 2)

theorem target_lemma : lemma_loomis_whitney_slice_cs_spec := by
  intro n a b
  exact Finset.sum_mul_sq_le_sq_mul_sq _ a b

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
