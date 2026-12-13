import ThabitPrimesDag.Specs
import Mathlib.Data.Nat.ModEq

open scoped Classical

namespace ThabitPrimesDag.ModFiveOneModFourEliminator


theorem mod5_thabit_eliminator_ok : ThabitPrimesDag.Specs.ModFiveOneModFourEliminatorSpec := by
  intro k hk
  have base : 2 ^ 4 ≡ 1 [MOD 5] := by decide
  have hpow : (2 ^ 4) ^ k ≡ 1 [MOD 5] := by simpa using base.pow k
  have hp : 2 ^ (4 * k + 1) ≡ 2 [MOD 5] := by
    rw [pow_succ, pow_mul]
    simpa using hpow.mul (Nat.ModEq.refl 2)
  have hm : (3 * 2 ^ (4 * k + 1)) % 5 = 1 := (Nat.ModEq.refl 3).mul hp
  have hlarge := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ 4*k+1 by omega)
  change 32 ≤ 2 ^ (4*k+1) at hlarge
  have hd : 5 ∣ (3 * 2 ^ (4*k+1) - 1) := by omega
  refine ⟨hd, fun hprime => ?_⟩
  have hh := (hprime.eq_one_or_self_of_dvd 5 hd).resolve_left (by decide)
  omega

end ThabitPrimesDag.ModFiveOneModFourEliminator
