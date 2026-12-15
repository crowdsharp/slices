/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_nt_abundant_12_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_nt_abundant_12_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-nt-abundant-12`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-nt-abundant-12/ (exclude .lake/) -/

import Mathlib.NumberTheory.Divisors

namespace CrowdSharp.Lemmas

/-- Smallest Abundant Number: σ(12) = 28 > 24. -/
noncomputable def lemma_w4_nt_abundant_12_spec : Prop :=
  2 * 12 < ∑ d ∈ Nat.divisors 12, d

theorem target_lemma : lemma_w4_nt_abundant_12_spec := by
  unfold lemma_w4_nt_abundant_12_spec
  decide +kernel

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
