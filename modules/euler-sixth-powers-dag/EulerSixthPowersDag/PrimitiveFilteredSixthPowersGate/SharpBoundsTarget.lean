import EulerSixthPowersDag.Specs

open scoped Classical

namespace EulerSixthPowersDag.PrimitiveFilteredSixthPowersGate


theorem primitive_filtered_sixth_gate_ok : EulerSixthPowersDag.Specs.PrimitiveFilteredSixthPowersGateSpec := by

  intro prim moduli small frontier a1 a2 a3 a4 a5 b h
  by_cases hb : b = 0
  · subst b
    have hz : a1 ^ 6 + a2 ^ 6 + a3 ^ 6 + a4 ^ 6 + a5 ^ 6 = 0 := by simpa using h
    have hpow (n : ℕ) (hn : n ^ 6 = 0) : n = 0 := by
      by_contra hne
      have hpos : 0 < n ^ 6 := Nat.pow_pos (Nat.pos_of_ne_zero hne)
      omega
    exact ⟨hpow _ (by omega), hpow _ (by omega), hpow _ (by omega),
      hpow _ (by omega), hpow _ (by omega), rfl⟩
  · obtain ⟨a, c, hc, hgcd, hsol⟩ := prim ⟨a1, a2, a3, a4, a5, b, by omega, h⟩
    by_cases hsmall : c ≤ 21
    · exact (small a c hc hsmall hgcd hsol).elim
    · obtain ⟨h7, h3, hf7, hf3⟩ := moduli a c hc hgcd hsol
      exact (frontier a c (by omega) h7 h3 hf7 hf3 hsol).elim


end EulerSixthPowersDag.PrimitiveFilteredSixthPowersGate
