import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comp_hastad_ksat_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comp_hastad_ksat_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comp-hastad-ksat-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comp-hastad-ksat-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Håstad Random k-SAT Threshold 1 - 2^{-k} Strictly Increases in k. -/
noncomputable def lemma_comp_hastad_ksat_monotone_spec : Prop :=
  ∀ k : ℕ, (1 : ℝ) - (1 / 2 : ℝ) ^ k < 1 - (1 / 2 : ℝ) ^ (k + 1)

theorem target_lemma : lemma_comp_hastad_ksat_monotone_spec := by
  intro k
  have hp : 0 < (1/2 : ℝ)^k := pow_pos (by norm_num) _
  rw [pow_succ]
  linarith only [hp]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
