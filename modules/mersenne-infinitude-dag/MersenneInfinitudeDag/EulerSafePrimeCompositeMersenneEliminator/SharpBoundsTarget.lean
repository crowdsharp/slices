import MersenneInfinitudeDag.Specs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

open scoped Classical

namespace MersenneInfinitudeDag.EulerSafePrimeCompositeMersenneEliminator

private theorem two_pow_above (p : ℕ) (hp : 3 < p) : 2*p+2 < 2^p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ p by omega)
  induction n with
  | zero => decide
  | succ n ih =>
    have h := ih (by omega)
    rw [show 4 + n.succ = (4+n)+1 by omega, pow_succ]
    omega

theorem euler_safe_prime_mersenne_ok : MersenneInfinitudeDag.Specs.EulerSafePrimeCompositeMersenneEliminatorSpec := by
  intro p hp hmod _ hq
  let q := 2*p+1
  let _ : Fact q.Prime := ⟨hq⟩
  have hq8 : q % 8 = 7 := by dsimp [q]; omega
  have hq2 : q % 2 ≠ 0 := by dsimp [q]; omega
  have hℓ : legendreSym q 2 = 1 := by
    rw [legendreSym.at_two (by dsimp [q]; omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hq2,hq8]
  have H := legendreSym.eq_pow (p := q) 2
  rw [hℓ, show q / 2 = p by dsimp [q]; omega] at H
  have hdiv : q ∣ 2^p-1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [Nat.cast_sub (by have := Nat.two_pow_pos p; omega), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    have H' : (2 : ZMod q)^p = 1 := by simpa using H.symm
    rw [H', sub_self]
  refine ⟨hdiv, fun hprime => ?_⟩
  have he := hprime.eq_one_or_self_of_dvd q hdiv
  have h := two_pow_above p hp
  dsimp [q] at he
  omega

end MersenneInfinitudeDag.EulerSafePrimeCompositeMersenneEliminator
