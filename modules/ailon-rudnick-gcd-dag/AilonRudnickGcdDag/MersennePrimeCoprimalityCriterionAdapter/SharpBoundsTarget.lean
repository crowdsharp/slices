import AilonRudnickGcdDag.Specs

namespace AilonRudnickGcdDag.MersennePrimeCoprimalityCriterionAdapter

theorem mersenne_coprime_crit_ok : Specs.MersennePrimeCoprimalityCriterionAdapterSpec := by
  intro p _ hp hd
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hd

#print axioms mersenne_coprime_crit_ok
end AilonRudnickGcdDag.MersennePrimeCoprimalityCriterionAdapter
