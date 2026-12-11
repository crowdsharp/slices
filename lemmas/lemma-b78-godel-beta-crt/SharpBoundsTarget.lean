import Mathlib.Data.Nat.ModEq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b78_godel_beta_crt_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b78_godel_beta_crt_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b78-godel-beta-crt`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b78-godel-beta-crt/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Gödel's β-Function Finite Sequence Coding via CRT: Enables arithmetization of syntax inside Peano Arithmetic. -/
noncomputable def lemma_b78_godel_beta_crt_spec : Prop :=
  ∀ (m₁ m₂ a₁ a₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → Nat.Coprime m₁ m₂ → ∃ x : ℕ, x % m₁ = a₁ % m₁ ∧ x % m₂ = a₂ % m₂

theorem target_lemma : lemma_b78_godel_beta_crt_spec := by
  intro m₁ m₂ a₁ a₂ _ _ h
  exact ⟨(Nat.chineseRemainder h a₁ a₂).val, (Nat.chineseRemainder h a₁ a₂).property⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
