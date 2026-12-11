/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_odd_sum_n12_exact_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_odd_sum_n12_exact_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-odd-sum-n12-exact`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-odd-sum-n12-exact/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Exact Check at n = 12: ∑_{k=0}^{11} (2k + 1) = 144 (`lemma-w6-odd-sum-n12-exact`):
    Verifies Galileo's odd-number sum explicitly at n = 12. -/
def lemma_w6_odd_sum_n12_exact_spec : Prop :=
  (∑ k ∈ Finset.range 12, (2 * k + 1)) = 144

theorem target_lemma : lemma_w6_odd_sum_n12_exact_spec := by
  unfold lemma_w6_odd_sum_n12_exact_spec
  decide +kernel

#print axioms target_lemma

end CrowdSharp.Lemmas
