/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_central_binomial_n3_check_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_central_binomial_n3_check_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-central-binomial-n3-check`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-central-binomial-n3-check/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Vandermonde

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Row n = 3 Squared Binomial Sum Equals C(6, 3) = 20 (`lemma-w7-central-binomial-n3-check`):
    Verifies the exact identity at n = 3. -/
def lemma_w7_central_binomial_n3_check_spec : Prop :=
  (Finset.range 4).sum (fun k => (Nat.choose 3 k) ^ 2) = Nat.choose 6 3

theorem target_lemma : lemma_w7_central_binomial_n3_check_spec := by
  exact Nat.sum_range_choose_sq 3

#print axioms target_lemma

end CrowdSharp.Lemmas
