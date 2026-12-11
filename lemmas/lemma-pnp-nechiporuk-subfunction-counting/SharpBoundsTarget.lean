/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_nechiporuk_subfunction_counting : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_nechiporuk_subfunction_counting := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-nechiporuk-subfunction-counting`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-nechiporuk-subfunction-counting/ (exclude .lake/) -/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Nečiporuk Pigeonhole Subfunction Lower Bound
CrowdSharp Structural Lemma `lemma-pnp-nechiporuk-subfunction-counting` (P vs. NP Buildup — `summit-pnp-circuit-formula-lbs`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-nechiporuk-subfunction-counting`. -/
def pnp_nechiporuk_subfunction_counting : Prop :=
  ∀ {α β : Type} [Fintype α] [DecidableEq β] (Φ : α → β),
    (Finset.univ.image Φ).card ≤ Fintype.card α

theorem target_lemma : pnp_nechiporuk_subfunction_counting := by
  intro α β _ _ Φ
  simpa using (Finset.card_image_le (s := Finset.univ) (f := Φ))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
