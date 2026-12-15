import SophieGermainDag.Specs
import Mathlib.Tactic.NormNum.Prime

namespace SophieGermainDag.SophieGermainPrefixShard100000

theorem sophie_germain_prefix_100000_ok : Specs.SophieGermainPrefixShard100000Spec := by
  intro N hN
  refine ⟨100043, hN.trans (by decide), ?_⟩
  change Nat.Prime 100043 ∧ Nat.Prime 200087
  constructor <;> norm_num

end SophieGermainDag.SophieGermainPrefixShard100000

#print axioms SophieGermainDag.SophieGermainPrefixShard100000.sophie_germain_prefix_100000_ok
