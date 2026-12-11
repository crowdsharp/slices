import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

import Mathlib.Data.Fintype.Prod

/-!
# Random Assignment Satisfies Exactly 7 of 8 Truth Assignments to a 3-Clause
CrowdSharp Structural Lemma `lemma-pnp-random-3sat-clause-7-8` (P vs. NP Buildup — `summit-pcp-hastad-ugc-maxcut`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-random-3sat-clause-7-8`. -/
def pnp_random_3sat_clause_7_8 : Prop :=
  (Finset.univ.filter (fun t : Bool × Bool × Bool => t.1 || t.2.1 || t.2.2)).card = 7

theorem target_lemma : pnp_random_3sat_clause_7_8 := by
  unfold pnp_random_3sat_clause_7_8
  decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
