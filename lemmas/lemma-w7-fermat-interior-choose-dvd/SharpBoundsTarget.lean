/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_fermat_interior_choose_dvd_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_fermat_interior_choose_dvd_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-fermat-interior-choose-dvd`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-fermat-interior-choose-dvd/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Dvd

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Prime p Divides Every Interior Binomial Coefficient C(p, k) (0 < k < p) (`lemma-w7-fermat-interior-choose-dvd`):
    Certifies the divisibility engine powering Freshman's Dream in characteristic p. -/
def lemma_w7_fermat_interior_choose_dvd_spec : Prop :=
  ∀ (p k : ℕ), Nat.Prime p → 0 < k → k < p → p ∣ Nat.choose p k

theorem target_lemma : lemma_w7_fermat_interior_choose_dvd_spec := by
  intro p k hp hk hkp
  exact hp.dvd_choose_self hk.ne' hkp

#print axioms target_lemma

end CrowdSharp.Lemmas
