import PolyaBurnsideDag.Specs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.GroupAction.Quotient

open PolyaBurnsideDag.Specs

namespace PolyaBurnsideDag.CyclicOrbitDivisibilityWitness

theorem cyclic_orbit_divisibility_ok : CyclicOrbitDivisibilityWitnessSpec := by
  classical
  intro n k hn
  letI : NeZero n := ⟨by omega⟩
  letI : AddAction (Fin n) (Fin n → Fin k) :=
    { vadd := fun r w i => w (i + r)
      zero_vadd := fun w => by
        funext i
        change w (i + 0) = w i
        rw [add_zero]
      add_vadd := fun r s w => by
        funext i
        change w (i + (r + s)) = w ((i + r) + s)
        rw [add_assoc] }
  let Ω := Quotient (AddAction.orbitRel (Fin n) (Fin n → Fin k))
  letI : Fintype Ω := Fintype.ofFinite _
  have hs (r : Fin n) (w : Fin n → Fin k) : r +ᵥ w = cyclicShiftWord n k r.val hn w := by
    rfl
  have hcard (r : Fin n) :
      ((Finset.univ : Finset (Fin n → Fin k)).filter (fun w => cyclicShiftWord n k r.val hn w = w)).card =
        Fintype.card (AddAction.fixedBy (Fin n → Fin k) r) := by
    rw [Fintype.card_of_subtype]
    intro w
    simp [AddAction.fixedBy, hs]
  have hBurnside := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (Fin n) (Fin n → Fin k)
  have hsum :
      (∑ r ∈ Finset.range n, (Finset.univ.filter
        (fun w : Fin n → Fin k => cyclicShiftWord n k r hn w = w)).card) =
        ∑ r : Fin n, Fintype.card (AddAction.fixedBy (Fin n → Fin k) r) := by
    simp_rw [← hcard]
    exact (Fin.sum_univ_eq_sum_range _ _).symm
  rw [hsum, hBurnside, Fintype.card_fin]
  exact Nat.dvd_mul_left _ _

#print axioms cyclic_orbit_divisibility_ok

end PolyaBurnsideDag.CyclicOrbitDivisibilityWitness
