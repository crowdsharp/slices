import WaringUniversalDag.Specs
import Mathlib.Tactic.Ring
namespace WaringUniversalDag.LiouvilleBiquadrateIdentityAdapter
open WaringUniversalDag.Specs
theorem liouville_biquadrate_id_ok : LiouvilleBiquadrateIdentityAdapterSpec := by
  intro x0 x1 x2 x3
  ring
#print axioms liouville_biquadrate_id_ok
end WaringUniversalDag.LiouvilleBiquadrateIdentityAdapter
