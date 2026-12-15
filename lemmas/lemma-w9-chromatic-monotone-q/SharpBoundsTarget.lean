import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w9_chromatic_monotone_q_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w9_chromatic_monotone_q_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-chromatic-monotone-q`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-chromatic-monotone-q/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Chromatic Polynomial Monotonicity in Colors q. -/
noncomputable def lemma_w9_chromatic_monotone_q_spec : Prop :=
  ∀ n q : ℕ, n ≤ q → Nat.factorial q / Nat.factorial (q - n) ≤ Nat.factorial (q + 1) / Nat.factorial (q + 1 - n)

theorem target_lemma : lemma_w9_chromatic_monotone_q_spec := by
  intro n q hn
  rw [← Nat.descFactorial_eq_div hn,← Nat.descFactorial_eq_div (Nat.le_trans hn (Nat.le_succ q))]
  induction n with
  | zero => simp only [Nat.descFactorial_zero,le_refl]
  | succ n ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.le_succ q) n) (ih (by omega))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
