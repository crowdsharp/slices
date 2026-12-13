import ScholzAdditionChainsDag.Specs

open scoped Classical

namespace ScholzAdditionChainsDag.NonDyadicNinePlusScholzGate


theorem non_dyadic_nine_plus_scholz_gate_ok : ScholzAdditionChainsDag.Specs.NonDyadicNinePlusScholzGateSpec := by
  intro ceiling dyadic small tail n h c hn hzero hend hstep
  have hc : Specs.IsAddChain h c n := ⟨hzero, hend, hstep⟩
  have result : ∃ h' c', h' ≤ n - 1 + h ∧ Specs.IsAddChain h' c' (2 ^ n - 1) := by
    by_cases hsmall : n ≤ 8
    · exact small n h c hn hsmall hc
    by_cases hpow : ∃ m : ℕ, n = 2 ^ m
    · obtain ⟨m, rfl⟩ := hpow
      exact dyadic ceiling m h c hc
    · exact tail n h c (by omega) hpow hc
  obtain ⟨h', c', hlen, hchain⟩ := result
  exact ⟨h', c', hlen, hchain.1, hchain.2.1, hchain.2.2⟩

end ScholzAdditionChainsDag.NonDyadicNinePlusScholzGate
