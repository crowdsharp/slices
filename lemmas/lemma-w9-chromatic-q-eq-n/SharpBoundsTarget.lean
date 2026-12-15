import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w9_chromatic_q_eq_n_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w9_chromatic_q_eq_n_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-chromatic-q-eq-n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-chromatic-q-eq-n/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Exact n-Coloring of Complete Graph P(K_n, n) = n!. -/
noncomputable def lemma_w9_chromatic_q_eq_n_spec : Prop :=
  ∀ n : ℕ, Nat.factorial n / Nat.factorial (n - n) = Nat.factorial n

theorem target_lemma : lemma_w9_chromatic_q_eq_n_spec := by
  intro n
  simp only [Nat.sub_self,Nat.factorial_zero,Nat.div_one]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
