import InverseGaloisRatDag.Specs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Equiv.Basic

namespace InverseGaloisRatDag.OrderOneTrivialGroupInverseGaloisEliminator

theorem card1_trivial_inv_galois_ok : Specs.OrderOneTrivialGroupInverseGaloisEliminatorSpec := by
  intro G _ _ h
  obtain ⟨unique⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h
  letI : Unique G := unique
  exact ⟨Polynomial.X, Polynomial.separable_X, ⟨MulEquiv.ofUnique⟩⟩

#print axioms card1_trivial_inv_galois_ok
end InverseGaloisRatDag.OrderOneTrivialGroupInverseGaloisEliminator
