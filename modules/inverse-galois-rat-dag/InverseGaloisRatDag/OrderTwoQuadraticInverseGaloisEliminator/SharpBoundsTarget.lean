import InverseGaloisRatDag.Specs
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Real.Irrational

namespace InverseGaloisRatDag.OrderTwoQuadraticInverseGaloisEliminator
open Polynomial

theorem card2_c2_inv_galois_ok : Specs.OrderTwoQuadraticInverseGaloisEliminatorSpec := by
  classical
  intro G _ _ hG
  let p : Polynomial ℚ := X ^ 2 - C 2
  have hp : Irreducible p := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro q h
    exact Nat.prime_two.not_isSquare (Rat.isSquare_natCast_iff.mp ⟨q, by simpa [pow_two] using h.symm⟩)
  have hpdeg : p.natDegree = 2 := natDegree_X_pow_sub_C _
  have hsep := hp.separable
  let _ : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  have congrRoot : Fintype.card (p.rootSet p.SplittingField) = 2 :=
    (card_rootSet_eq_natDegree hsep (SplittingField.splits p)).trans hpdeg
  have hUpper : Fintype.card p.Gal ≤ 2 := calc
    _ ≤ Fintype.card (Equiv.Perm (p.rootSet p.SplittingField)) :=
      Fintype.card_le_of_injective _ (Gal.galActionHom_injective p p.SplittingField)
    _ = 2 := by rw [Fintype.card_perm, congrRoot]; decide
  have hdvd := Gal.prime_degree_dvd_card hp (hpdeg.symm ▸ Nat.prime_two)
  rw [hpdeg, Nat.card_eq_fintype_card] at hdvd
  have hpos : 0 < Fintype.card p.Gal := Fintype.card_pos
  have hCard : Nat.card p.Gal = 2 := by rw [Nat.card_eq_fintype_card]; omega
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨p, hsep, ⟨mulEquivOfPrimeCardEq hCard ?_⟩⟩
  rwa [Nat.card_eq_fintype_card]

#print axioms card2_c2_inv_galois_ok
end InverseGaloisRatDag.OrderTwoQuadraticInverseGaloisEliminator
