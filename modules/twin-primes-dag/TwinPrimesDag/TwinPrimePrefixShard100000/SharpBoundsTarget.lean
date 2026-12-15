import TwinPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

namespace TwinPrimesDag.TwinPrimePrefixShard100000

theorem twin_prime_prefix_100000_ok : TwinPrimesDag.Specs.TwinPrimePrefixShard100000Spec := by
  intro N hN
  refine ⟨100151, le_trans hN (by decide), ?_, ?_⟩ <;> norm_num

end TwinPrimesDag.TwinPrimePrefixShard100000
