/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b61_gauss_totient_sum_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b61_gauss_totient_sum_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b61-gauss-totient-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b61-gauss-totient-sum/ (exclude .lake/) -/

import Mathlib.Data.Nat.Totient

namespace CrowdSharp.Lemmas

/-- Gauss Totient Divisor Sum Lemma: ∑_{d | n} φ(d) = n -/
noncomputable def lem_b61_gauss_totient_sum_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∑ d ∈ Nat.divisors n, Nat.totient d) = n

theorem target_lemma : lem_b61_gauss_totient_sum_spec := by
  intro n _
  exact Nat.sum_totient n

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
