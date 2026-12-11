/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b89_liu_pass_owf_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b89_liu_pass_owf_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b89-liu-pass-owf`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b89-liu-pass-owf/ (exclude .lake/) -/

import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Liu–Pass Meta-Complexity Characterization of One-Way Functions: Equates Minicrypt with average-case time-bounded Kolmogorov complexity. -/
noncomputable def lemma_b89_liu_pass_owf_spec : Prop :=
  ∀ (n s : ℕ), s + 2 ≤ n → 2 ^ (s + 1) ≤ 2 ^ (n - 1)

theorem target_lemma : lemma_b89_liu_pass_owf_spec := by
  intro n s h
  exact Nat.pow_le_pow_right (by decide) (by omega)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
