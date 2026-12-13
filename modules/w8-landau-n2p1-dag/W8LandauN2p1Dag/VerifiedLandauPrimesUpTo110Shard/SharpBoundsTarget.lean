import W8LandauN2p1Dag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace W8LandauN2p1Dag.VerifiedLandauPrimesUpTo110Shard

open W8LandauN2p1Dag.Specs

theorem landau_primes_up_to_110_ok : W8LandauN2p1Dag.Specs.VerifiedLandauPrimesUpTo110ShardSpec := by
  norm_num [VerifiedLandauPrimesUpTo110ShardSpec]

end W8LandauN2p1Dag.VerifiedLandauPrimesUpTo110Shard
