import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b83_sobolev_embedding_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b83_sobolev_embedding_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b83-sobolev-embedding`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b83-sobolev-embedding/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Sobolev Critical Embedding Theorem (n ≥ 3): Sets the critical nonlinearity exponent across elliptic and dispersive PDEs. -/
noncomputable def lemma_b83_sobolev_embedding_spec : Prop :=
  ∀ (n : ℝ), 3 ≤ n → 2 < (2 * n) / (n - 2) ∧ 1 / ((2 * n) / (n - 2)) = (1 : ℝ) / 2 - 1 / n

theorem target_lemma : lemma_b83_sobolev_embedding_spec := by
  intro n hn
  have hpos : 0 < n - 2 := by linarith only [hn]
  have hnpos : 0 < n := by linarith only [hn]
  constructor
  · apply (lt_div_iff₀ hpos).2
    linarith only
  · have hquot : 2*n / (n-2) ≠ 0 := ne_of_gt (div_pos (by linarith only [hnpos]) hpos)
    field_simp [hquot,ne_of_gt hnpos,ne_of_gt hpos] <;> ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
