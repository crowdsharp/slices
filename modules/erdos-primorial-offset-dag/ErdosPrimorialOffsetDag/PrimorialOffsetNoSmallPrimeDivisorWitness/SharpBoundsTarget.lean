import ErdosPrimorialOffsetDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped Classical

namespace ErdosPrimorialOffsetDag.PrimorialOffsetNoSmallPrimeDivisorWitness


theorem primorial_no_small_div_ok : ErdosPrimorialOffsetDag.Specs.PrimorialOffsetNoSmallPrimeDivisorWitnessSpec := by
  intro p q _ _ hq hpq r hr hrp hsum
  have hmem : r ∈ (Finset.Icc 1 p).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.pos, hrp⟩, hr⟩
  have hprod : r ∣ ErdosPrimorialOffsetDag.Specs.primorialUpTo p :=
    Finset.dvd_prod_of_mem id hmem
  have hdiv : r ∣ q := (Nat.dvd_add_iff_right hprod).2 hsum
  rcases hq.eq_one_or_self_of_dvd r hdiv with h | h
  · exact hr.ne_one h
  · omega

end ErdosPrimorialOffsetDag.PrimorialOffsetNoSmallPrimeDivisorWitness
