import EffectiveAbcDag.Specs
import Mathlib.Tactic.Ring

namespace EffectiveAbcDag.HighQualityDyadicTriplesWitness

theorem high_quality_dyadic_abc_ok : Specs.HighQualityDyadicTriplesWitnessSpec := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hzero : k = 0
      · subst k
        decide
      obtain ⟨d, hd⟩ := ih (by omega)
      have hpos : 0 < (3 : ℕ) ^ (2 ^ k) := Nat.pow_pos (by decide)
      have hbase : (3 : ℕ) ^ (2 ^ k) = 2 ^ (k + 2) * d + 1 := by omega
      have hsquare : (3 : ℕ) ^ (2 ^ (k + 1)) =
          2 ^ (k + 1 + 2) * (d + 2 ^ (k + 1) * d ^ 2) + 1 := by
        rw [pow_succ (2 : ℕ) k, pow_mul, hbase, show k + 1 + 2 = (k + 1) + 1 + 1 by omega,
          show k + 2 = (k + 1) + 1 by omega]
        simp only [pow_succ (2 : ℕ) ((k + 1) + 1), pow_succ (2 : ℕ) (k + 1)]
        ring
      exact ⟨d + 2 ^ (k + 1) * d ^ 2, by omega⟩

end EffectiveAbcDag.HighQualityDyadicTriplesWitness
