import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_shearer_lll_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_shearer_lll_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-shearer-lll-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-shearer-lll-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Shearer LLL Threshold Positivity p_c(d) > 0. -/
noncomputable def lemma_w8_shearer_lll_pos_spec : Prop :=
  ∀ d : ℕ, 2 ≤ d → 0 < (((d - 1) ^ (d - 1) : ℕ) : ℝ) / ((d ^ d : ℕ) : ℝ)

theorem target_lemma : lemma_w8_shearer_lll_pos_spec := by
  intro d hd
  have h : 0 < d - 1 := by omega
  have h' : 0 < d := by omega
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
