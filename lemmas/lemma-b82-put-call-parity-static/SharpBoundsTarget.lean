import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b82_put_call_parity_static_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b82_put_call_parity_static_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b82-put-call-parity-static`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b82-put-call-parity-static/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Model-Free Put–Call Parity Replication Lemma: Links European calls, puts, and forwards without distributional assumptions. -/
noncomputable def lemma_b82_put_call_parity_static_spec : Prop :=
  ∀ (S_T K : ℝ), max (S_T - K) 0 - max (K - S_T) 0 = S_T - K

theorem target_lemma : lemma_b82_put_call_parity_static_spec := by
  intro s k
  rcases le_total s k with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    linarith
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
