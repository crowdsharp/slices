import PolignacKtuplesDag.Specs

open scoped Classical

namespace PolignacKtuplesDag.TwinPrimeKOneEquivalenceAdapter


theorem twin_prime_k1_polignac_ok : PolignacKtuplesDag.Specs.TwinPrimeKOneEquivalenceAdapterSpec := by
  intro p hp
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro h
    refine ⟨h.1,h.2,?_⟩
    intro m hm hmprime
    have hI := Finset.mem_Icc.mp hm
    have hmp : m = p+1 := by omega
    subst m
    have hodd := h.1.eq_two_or_odd.resolve_left (by omega)
    have htwo := hmprime.eq_two_or_odd
    omega

end PolignacKtuplesDag.TwinPrimeKOneEquivalenceAdapter
