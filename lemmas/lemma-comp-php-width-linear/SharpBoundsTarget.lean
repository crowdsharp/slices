import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comp_php_width_linear_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comp_php_width_linear_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comp-php-width-linear`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comp-php-width-linear/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- PHP Resolution Width Lower Bound 2·⌈n/2⌉ ≥ n. -/
noncomputable def lemma_comp_php_width_linear_spec : Prop :=
  ∀ n : ℕ, n ≤ 2 * ((n + 1) / 2)

theorem target_lemma : lemma_comp_php_width_linear_spec := by
  intro n
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
