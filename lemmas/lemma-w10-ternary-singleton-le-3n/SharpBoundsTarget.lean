import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_ternary_singleton_le_3n_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_ternary_singleton_le_3n_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-ternary-singleton-le-3n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-ternary-singleton-le-3n/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Ternary Singleton Bound Dominated by 3^n. -/
noncomputable def lemma_w10_ternary_singleton_le_3n_spec : Prop :=
  ∀ n d : ℕ, 1 ≤ d → d ≤ n → 3 ^ (n - d + 1) ≤ 3 ^ n

theorem target_lemma : lemma_w10_ternary_singleton_le_3n_spec := by
  intro n d hd hdn
  exact Nat.pow_le_pow_right (by decide) (by omega)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
