import ShortIntervalP2Dag.Specs
import Mathlib.NumberTheory.Bertrand

open scoped Classical

namespace ShortIntervalP2Dag.BertrandSuperLinearShortP2Eliminator


theorem bertrand_short_p2_ok : ShortIntervalP2Dag.Specs.BertrandSuperLinearShortP2EliminatorSpec := by
  intro ε hε N hN
  have hb : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow := Real.rpow_le_rpow_of_exponent_le hb hε
  rw [Real.rpow_one] at hpow
  have hceil : N ≤ Nat.ceil ((N : ℝ) ^ ε) := by
    exact_mod_cast hpow.trans (Nat.le_ceil ((N : ℝ) ^ ε))
  obtain ⟨p, hp, hNp, hpN⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  exact ⟨p, Finset.mem_Icc.mpr ⟨hNp.le, by omega⟩, Or.inl hp⟩

end ShortIntervalP2Dag.BertrandSuperLinearShortP2Eliminator
