import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

import Mathlib.Data.Fintype.Prod

/-!
# Random 2-Coloring Cuts Every Graph Edge with Probability 1/2
CrowdSharp Structural Lemma `lemma-pnp-maxcut-single-edge-half` (P vs. NP Buildup — `summit-pcp-hastad-ugc-maxcut`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-maxcut-single-edge-half`. -/
def pnp_maxcut_single_edge_half : Prop :=
  (Finset.univ.filter (fun p : Bool × Bool => p.1 ≠ p.2)).card = 2

theorem target_lemma : pnp_maxcut_single_edge_half := by
  unfold pnp_maxcut_single_edge_half
  decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
