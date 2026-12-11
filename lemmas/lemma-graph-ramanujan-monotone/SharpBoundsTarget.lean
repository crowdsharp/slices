import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_graph_ramanujan_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_graph_ramanujan_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-graph-ramanujan-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-graph-ramanujan-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Monotonicity of Ramanujan Threshold 2√(d-1) in d. -/
noncomputable def lemma_graph_ramanujan_monotone_spec : Prop :=
  ∀ d₁ d₂ : ℕ, 1 ≤ d₁ → d₁ ≤ d₂ → (2 : ℝ) * Real.sqrt ((d₁ : ℝ) - 1) ≤ 2 * Real.sqrt ((d₂ : ℝ) - 1)

theorem target_lemma : lemma_graph_ramanujan_monotone_spec := by
  intro d₁ d₂ _ hd
  have h : (d₁ : ℝ) ≤ d₂ := by exact_mod_cast hd
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right h 1)) (by positivity)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
