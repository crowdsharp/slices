import FortunePrimorialDag.Specs

open scoped Classical

namespace FortunePrimorialDag.SubQuadraticOffsetAutomaticPrimeEliminator


theorem sub_quadratic_fortune_ok : FortunePrimorialDag.Specs.SubQuadraticOffsetAutomaticPrimeEliminatorSpec := by
  intro hex p m hp hm hbound hprime
  by_contra h
  have hmpos : 0 < m := by omega
  have hfac := Nat.minFac_prime (show m ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self hmpos h
  have hle : m.minFac ≤ p := by
    by_contra hno
    have hle' : p+1 ≤ m.minFac := by omega
    have hs : (p+1)^2 ≤ m.minFac^2 := Nat.pow_le_pow_left hle' _
    omega
  exact (hex p m hp hm hprime).2 m.minFac hfac hle m.minFac_dvd

end FortunePrimorialDag.SubQuadraticOffsetAutomaticPrimeEliminator
