import Mathlib.Algebra.Ring.Parity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.dyadic_collatz_even_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : dyadic_collatz_even_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-dyadic-binomial-collatz`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-dyadic-binomial-collatz/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Parity identity: for any odd integer n, 3n + 1 is even so 2 ∣ (3n + 1). -/
def dyadic_collatz_even_spec : Prop :=
  ∀ n : ℕ, Odd n → 2 ∣ (3 * n + 1)

theorem target_lemma : dyadic_collatz_even_spec := by
  rintro n ⟨k, hk⟩
  exact ⟨3*k+2, by omega⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
