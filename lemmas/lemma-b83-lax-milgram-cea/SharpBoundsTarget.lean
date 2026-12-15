import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b83_lax_milgram_cea_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b83_lax_milgram_cea_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b83-lax-milgram-cea`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b83-lax-milgram-cea/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Lax–Milgram & Céa Quasi-Optimality Theorem: Guarantees existence, uniqueness, and FEM convergence for coercive elliptic PDEs. -/
noncomputable def lemma_b83_lax_milgram_cea_spec : Prop :=
  ∀ (M α err_best : ℝ), 0 < α → α ≤ M → 0 ≤ err_best → err_best ≤ (M / α) * err_best

theorem target_lemma : lemma_b83_lax_milgram_cea_spec := by
  intro M α err hα hM he
  have hcoef : 1 ≤ M / α := (le_div_iff₀ hα).mpr (by simpa only [one_mul] using hM)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef he

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
