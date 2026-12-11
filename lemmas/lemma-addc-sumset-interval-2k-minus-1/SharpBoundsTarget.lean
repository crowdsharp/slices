/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.addc_sumset_interval_2k_minus_1 : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : addc_sumset_interval_2k_minus_1 := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-addc-sumset-interval-2k-minus-1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-sumset-interval-2k-minus-1/ (exclude .lake/) -/

import Mathlib.Data.Nat.Basic

/-!
# Exact Sumset Size of Interval {0, ..., k-1} + {0, ..., k-1} = {0, ..., 2k-2}
CrowdSharp Structural Lemma `lemma-addc-sumset-interval-2k-minus-1` (Additive Combinatorics — `summit-additive-sumsets-cauchy-davenport`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-sumset-interval-2k-minus-1`. -/
def addc_sumset_interval_2k_minus_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (k - 1) + (k - 1) + 1 = 2 * k - 1

theorem target_lemma : addc_sumset_interval_2k_minus_1 := by
  intro k hk
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
