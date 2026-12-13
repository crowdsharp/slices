import CullenWoodallPrimesDag.Specs
import Mathlib.Data.ZMod.Basic

open scoped Classical

namespace CullenWoodallPrimesDag.WoodallEvenDyadicCompositeEliminator


theorem woodall_even_dyadic_ok : CullenWoodallPrimesDag.Specs.WoodallEvenDyadicCompositeEliminatorSpec := by
  intro m hm
  let n := 2 ^ (2 * m)
  change 3 ∣ (n * 2 ^ n - 1) ∧ ¬ Nat.Prime (n * 2 ^ n - 1)
  have hn : 4 ≤ n := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 2 ≤ 2*m by omega)
  have hnEven : Even n := by
    obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * m = r + 1 := ⟨2*m-1, by omega⟩
    unfold n
    rw [hr, pow_succ]
    exact ⟨2^r, by omega⟩
  have hEven : Even (2*m+n) := (show Even (2*m) from ⟨m, by omega⟩).add hnEven
  have hbound : 2 ≤ 2^n := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ n by omega)
  have hmulp := Nat.mul_le_mul_left n hbound
  have hdiv : 3 ∣ (n*2^n-1) := by
    apply (ZMod.natCast_eq_zero_iff _ 3).mp
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have he : n * 2 ^ n = 2 ^ (2*m+n) := by exact (pow_add _ _ _).symm
    rw [he, Nat.cast_pow, Nat.cast_ofNat, show (2 : ZMod 3) = -1 by decide,
      hEven.neg_pow, one_pow, sub_self]
  exact ⟨hdiv, fun hp => by
    have h := hp.eq_one_or_self_of_dvd 3 hdiv
    omega⟩

end CullenWoodallPrimesDag.WoodallEvenDyadicCompositeEliminator
