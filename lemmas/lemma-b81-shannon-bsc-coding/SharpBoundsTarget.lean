import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b81_shannon_bsc_coding_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b81_shannon_bsc_coding_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b81-shannon-bsc-coding`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b81-shannon-bsc-coding/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Shannon Noisy-Channel Coding Theorem for BSC(p): Sets the fundamental reliable communication rate limit. -/
noncomputable def lemma_b81_shannon_bsc_coding_spec : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 → 0 ≤ 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

private theorem capacityNonneg (p : ℝ) :
    0 ≤ 1 + (p*Real.log p+(1-p)*Real.log (1-p))/Real.log 2 := by
  have h := Real.binEntropy_le_log_two (p := p)
  rw [Real.binEntropy,Real.log_inv,Real.log_inv] at h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (-1:ℝ) ≤ (p*Real.log p+(1-p)*Real.log (1-p))/Real.log 2 :=
    (le_div_iff₀ hlog).2 (by linarith only [h])
  linarith only [hdiv]

theorem target_lemma : lemma_b81_shannon_bsc_coding_spec := by
  intro p hp hp'
  exact capacityNonneg p

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
