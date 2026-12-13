import LehmerTotientDag.Specs

open scoped Classical

namespace LehmerTotientDag.PrimePowerLehmerEliminator


theorem prime_power_lehmer_ok : LehmerTotientDag.Specs.PrimePowerLehmerEliminatorSpec := by
  intro p k hp hk h
  have hφ : p ∣ Nat.totient (p ^ k) := by
    rw [Nat.totient_prime_pow hp (by omega)]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : k - 1 ≠ 0)) _
  have hsub : p ∣ p ^ k - 1 := hφ.trans (Nat.dvd_of_mod_eq_zero h)
  have hpw : p ∣ p ^ k := dvd_pow_self p (by omega : k ≠ 0)
  have hpw' : 1 ≤ p ^ k := Nat.pow_pos hp.pos
  have hOne := (Nat.dvd_sub_iff_right hpw' hpw).mp hsub
  exact hp.ne_one (Nat.dvd_one.mp hOne)

end LehmerTotientDag.PrimePowerLehmerEliminator
