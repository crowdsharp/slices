import ShortApPrimesDag.Specs

namespace ShortApPrimesDag.SubUnitShortIntervalPrimesApGate

theorem subunit_short_ap_gate_ok : Specs.SubUnitShortIntervalPrimesApGateSpec := by
  intro large _ canonical small ε hε q a hq hgcd
  by_cases h₁ : 1 ≤ ε
  · exact large ε h₁ q a hq hgcd
  have hq' : 0 < q := by omega
  have hgcd' := ((canonical q a 0 hq).1).mp hgcd
  obtain ⟨N₀, hN₀⟩ := small ε hε (lt_of_not_ge h₁) q (a % q) hq (Nat.mod_lt a hq') hgcd'
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨p, hp, hprime, hmod⟩ := hN₀ N hN
  exact ⟨p, hp, hprime, ((canonical q a p hq).2).mpr hmod⟩

#print axioms subunit_short_ap_gate_ok
end ShortApPrimesDag.SubUnitShortIntervalPrimesApGate
