import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comb_lah_k1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comb_lah_k1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comb-lah-k1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comb-lah-k1/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Single-Block Lah Number L(n, 1) = n! for n ≥ 1. -/
noncomputable def lemma_w3_comb_lah_k1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.choose (n - 1) 0 * Nat.factorial n / Nat.factorial 1 = Nat.factorial n

theorem target_lemma : lemma_w3_comb_lah_k1_spec := by
  intro n _
  simp only [Nat.choose_zero_right, Nat.factorial_one, Nat.one_mul, Nat.div_one]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
