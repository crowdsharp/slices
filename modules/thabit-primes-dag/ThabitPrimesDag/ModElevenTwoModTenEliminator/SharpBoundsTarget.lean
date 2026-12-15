import ThabitPrimesDag.Specs
import Mathlib.Data.Nat.ModEq

open scoped Classical

namespace ThabitPrimesDag.ModElevenTwoModTenEliminator


theorem mod11_thabit_eliminator_ok : ThabitPrimesDag.Specs.ModElevenTwoModTenEliminatorSpec := by
  intro k hk
  have base : 2 ^ 10 ≡ 1 [MOD 11] := by decide
  have hpow : (2 ^ 10) ^ k ≡ 1 [MOD 11] := by simpa using base.pow k
  have hp : 2 ^ (10 * k + 2) ≡ 4 [MOD 11] := by
    rw [pow_add, pow_mul]
    change ((2^10)^k * 4) ≡ 4 [MOD 11]
    simpa using hpow.mul (Nat.ModEq.refl 4)
  have hm : (3 * 2 ^ (10 * k + 2)) % 11 = 1 := (Nat.ModEq.refl 3).mul hp
  have hlarge := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 10*k+2 by omega)
  change 16 ≤ 2 ^ (10*k+2) at hlarge
  have hd : 11 ∣ (3 * 2 ^ (10*k+2) - 1) := by omega
  refine ⟨hd, fun hprime => ?_⟩
  have hh := (hprime.eq_one_or_self_of_dvd 11 hd).resolve_left (by decide)
  omega

end ThabitPrimesDag.ModElevenTwoModTenEliminator
