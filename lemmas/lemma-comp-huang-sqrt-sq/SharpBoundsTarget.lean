import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comp_huang_sqrt_sq_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comp_huang_sqrt_sq_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comp-huang-sqrt-sq`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comp-huang-sqrt-sq/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Huang Sensitivity Square Identity (√n)² = n. -/
noncomputable def lemma_comp_huang_sqrt_sq_spec : Prop :=
  ∀ n : ℕ, (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ)

theorem target_lemma : lemma_comp_huang_sqrt_sq_spec := by
  intro n
  exact Real.sq_sqrt (Nat.cast_nonneg n)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
