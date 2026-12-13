import LehmerTotientDag.Specs

open scoped Classical

namespace LehmerTotientDag.EvenCompositeLehmerEliminator


theorem even_composite_lehmer_ok : LehmerTotientDag.Specs.EvenCompositeLehmerEliminatorSpec := by
  intro n hn hev hmod
  have hφ : 2 ∣ n.totient := even_iff_two_dvd.mp (Nat.totient_even hn)
  have hd : n.totient ∣ n - 1 := Nat.dvd_of_mod_eq_zero hmod
  have h2 : (n - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd (hφ.trans hd)
  omega

end LehmerTotientDag.EvenCompositeLehmerEliminator
