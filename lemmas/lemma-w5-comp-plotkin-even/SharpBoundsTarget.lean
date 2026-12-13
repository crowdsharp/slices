import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_comp_plotkin_even_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_comp_plotkin_even_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-comp-plotkin-even`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-comp-plotkin-even/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Plotkin Bound 2⌊d/(2d-n)⌋ is Always Even. -/
noncomputable def lemma_w5_comp_plotkin_even_spec : Prop :=
  ∀ n d : ℕ, 2 ∣ (2 * (d / (2 * d - n)))

theorem target_lemma : lemma_w5_comp_plotkin_even_spec := by
  intro n d
  exact ⟨d/(2*d-n), rfl⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
