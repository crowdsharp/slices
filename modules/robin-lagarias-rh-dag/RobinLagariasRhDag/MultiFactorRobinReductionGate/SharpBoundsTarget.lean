import RobinLagariasRhDag.Specs

open scoped Classical

namespace RobinLagariasRhDag.MultiFactorRobinReductionGate

open RobinLagariasRhDag.Specs
theorem multi_factor_robin_gate_ok : RobinLagariasRhDag.Specs.MultiFactorRobinReductionGateSpec := by
  intro powers semiprimes prefixProof frontier n hn
  change SatisfiesRobin n
  by_cases hSmall : n ≤ 10000
  · exact prefixProof n hn hSmall
  by_cases hPower : ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p^k
  · obtain ⟨p,k,hp,hk,rfl⟩ := hPower
    exact powers p k hp hk hn
  by_cases hPair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p*q
  · obtain ⟨p,q,hp,hq,hpq,rfl⟩ := hPair
    exact semiprimes p q hp hq hpq hn
  exact frontier n (by omega) hPower hPair


end RobinLagariasRhDag.MultiFactorRobinReductionGate
