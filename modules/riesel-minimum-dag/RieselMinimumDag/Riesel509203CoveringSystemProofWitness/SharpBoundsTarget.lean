import RieselMinimumDag.Specs
import Mathlib.Data.Nat.ModEq

namespace RieselMinimumDag.Riesel509203CoveringSystemProofWitness
open Specs

private theorem divisible_on_residue {p m r n : ℕ}
    (hp : 2 ≤ p) (hr : n % m = r) (hpow : 2^m % p = 1)
    (hbase : 509203*2^r % p = 1) :
    p ∣ (509203*2^n-1) := by
  have hp₁ : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have h : 2^m ≡ 1 [MOD p] := hpow.trans hp₁.symm
  have hh := (h.pow (n/m)).mul (Nat.ModEq.refl (509203*2^r))
  have hn : m*(n/m)+r = n := by simpa [hr, Nat.add_comm] using Nat.mod_add_div n m
  have he : (2^m)^(n/m)*(509203*2^r) = 509203*2^n := by
    calc
      _ = 509203*2^(m*(n/m)+r) := by rw [pow_add,pow_mul]; ac_rfl
      _ = _ := congrArg (fun t => 509203*2^t) hn
  change ((2^m)^(n/m)*(509203*2^r)) % p = (1^(n/m)*(509203*2^r)) % p at hh
  rw [he,one_pow,one_mul,hbase] at hh
  refine ⟨(509203*2^n)/p, ?_⟩
  have dd := Nat.mod_add_div (509203*2^n) p
  rw [hh] at dd
  omega

private theorem cover (n : ℕ) :
    n%2=0 ∨ n%4=1 ∨ n%3=2 ∨ n%12=7 ∨ n%8=7 ∨ n%24=3 := by
  have small : ∀ t : Fin 24, t.val%2=0 ∨ t.val%4=1 ∨ t.val%3=2 ∨
      t.val%12=7 ∨ t.val%8=7 ∨ t.val%24=3 := by decide
  have h := small ⟨n%24,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 24),Nat.mod_mod] using h

theorem riesel_509203_covering_ok : Riesel509203CoveringSystemProofWitnessSpec := by
  refine ⟨by decide, fun n _ prime => ?_⟩
  have big : 241 < 509203*2^n-1 := by
    have hx := Nat.mul_le_mul_left 509203 (Nat.one_le_pow n 2 (by decide))
    omega
  have reject (p : ℕ) (hp : 2 ≤ p) (hq : p ≤ 241) (hd : p ∣ (509203*2^n-1)) : False := by
    exact (Nat.ne_of_lt (hq.trans_lt big)) ((Nat.dvd_prime_two_le prime hp).mp hd)
  rcases cover n with h | h | h | h | h | h
  · exact reject 3 (by decide) (by decide) (divisible_on_residue (by decide) h (by decide) (by decide))
  · exact reject 5 (by decide) (by decide) (divisible_on_residue (by decide) h (by decide) (by decide))
  · exact reject 7 (by decide) (by decide) (divisible_on_residue (by decide) h (by decide) (by decide))
  · exact reject 13 (by decide) (by decide) (divisible_on_residue (by decide) h (by decide) (by decide))
  · exact reject 17 (by decide) (by decide) (divisible_on_residue (by decide) h (by decide) (by decide))
  · exact reject 241 (by decide) (by decide) (divisible_on_residue (by decide) h (by decide) (by decide))

#print axioms riesel_509203_covering_ok
end RieselMinimumDag.Riesel509203CoveringSystemProofWitness
