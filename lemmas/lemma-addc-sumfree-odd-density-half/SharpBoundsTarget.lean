/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.addc_sumfree_odd_density_half : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : addc_sumfree_odd_density_half := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-addc-sumfree-odd-density-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-sumfree-odd-density-half/ (exclude .lake/) -/

import Mathlib.Data.Nat.Basic

/-!
# Odd Integers Form a Sum-Free Set of Density 1/2 in {1, ..., 2n}
CrowdSharp Structural Lemma `lemma-addc-sumfree-odd-density-half` (Additive Combinatorics — `summit-schur-vdw-ramsey`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-sumfree-odd-density-half`. -/
def addc_sumfree_odd_density_half : Prop :=
  ∀ a b : ℕ, a % 2 = 1 → b % 2 = 1 → (a + b) % 2 = 0

theorem target_lemma : addc_sumfree_odd_density_half := by
  intro a b ha hb
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
