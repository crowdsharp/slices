import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_johnson_w2_formula_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_johnson_w2_formula_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-johnson-w2-formula`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-johnson-w2-formula/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Johnson Bound for Weight-2 Codes A(n, 4, 2) ≤ ⌊n/2⌋. -/
noncomputable def lemma_w7_johnson_w2_formula_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n * ((n - 1) / (2 - 1))) / 2 = n * (n - 1) / 2

theorem target_lemma : lemma_w7_johnson_w2_formula_spec := by
  intro n _
  simp only [Nat.reduceSub, Nat.div_one]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
