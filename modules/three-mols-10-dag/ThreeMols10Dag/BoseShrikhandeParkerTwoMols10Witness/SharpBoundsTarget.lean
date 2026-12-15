import ThreeMols10Dag.Specs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace ThreeMols10Dag.BoseShrikhandeParkerTwoMols10Witness

open Specs

-- Parker's 1959 order-ten construction, using q = 7 and the primitive element 3.
-- https://doi.org/10.1073/pnas.45.6.859
private def first (i j : Fin 10) : Fin 10 :=
  (#[#[0, 4, 1, 9, 2, 8, 7, 6, 5, 3],
    #[7, 1, 5, 2, 9, 3, 8, 0, 6, 4],
    #[8, 7, 2, 6, 3, 9, 4, 1, 0, 5],
    #[5, 8, 7, 3, 0, 4, 9, 2, 1, 6],
    #[9, 6, 8, 7, 4, 1, 5, 3, 2, 0],
    #[6, 9, 0, 8, 7, 5, 2, 4, 3, 1],
    #[3, 0, 9, 1, 8, 7, 6, 5, 4, 2],
    #[2, 3, 4, 5, 6, 0, 1, 7, 8, 9],
    #[4, 5, 6, 0, 1, 2, 3, 8, 9, 7],
    #[1, 2, 3, 4, 5, 6, 0, 9, 7, 8]] : Array (Array (Fin 10)))[i.val]![j.val]!

private def second (i j : Fin 10) : Fin 10 :=
  (#[#[0, 9, 7, 6, 8, 3, 5, 1, 2, 4],
    #[6, 1, 9, 7, 0, 8, 4, 2, 3, 5],
    #[5, 0, 2, 9, 7, 1, 8, 3, 4, 6],
    #[8, 6, 1, 3, 9, 7, 2, 4, 5, 0],
    #[3, 8, 0, 2, 4, 9, 7, 5, 6, 1],
    #[7, 4, 8, 1, 3, 5, 9, 6, 0, 2],
    #[9, 7, 5, 8, 2, 4, 6, 0, 1, 3],
    #[1, 2, 3, 4, 5, 6, 0, 7, 9, 8],
    #[2, 3, 4, 5, 6, 0, 1, 8, 7, 9],
    #[4, 5, 6, 0, 1, 2, 3, 9, 8, 7]] : Array (Array (Fin 10)))[i.val]![j.val]!

private def restore (x : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  (#[#[(0, 0), (4, 9), (1, 7), (9, 6), (2, 8), (8, 3), (7, 5), (6, 1), (5, 2), (3, 4)],
    #[(7, 6), (1, 1), (5, 9), (2, 7), (9, 0), (3, 8), (8, 4), (0, 2), (6, 3), (4, 5)],
    #[(8, 5), (7, 0), (2, 2), (6, 9), (3, 7), (9, 1), (4, 8), (1, 3), (0, 4), (5, 6)],
    #[(5, 8), (8, 6), (7, 1), (3, 3), (0, 9), (4, 7), (9, 2), (2, 4), (1, 5), (6, 0)],
    #[(9, 3), (6, 8), (8, 0), (7, 2), (4, 4), (1, 9), (5, 7), (3, 5), (2, 6), (0, 1)],
    #[(6, 7), (9, 4), (0, 8), (8, 1), (7, 3), (5, 5), (2, 9), (4, 6), (3, 0), (1, 2)],
    #[(3, 9), (0, 7), (9, 5), (1, 8), (8, 2), (7, 4), (6, 6), (5, 0), (4, 1), (2, 3)],
    #[(2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (0, 6), (1, 0), (7, 7), (9, 8), (8, 9)],
    #[(4, 2), (5, 3), (6, 4), (0, 5), (1, 6), (2, 0), (3, 1), (9, 9), (8, 7), (7, 8)],
    #[(1, 4), (2, 5), (3, 6), (4, 0), (5, 1), (6, 2), (0, 3), (8, 8), (7, 9), (9, 7)]] : Array (Array (Fin 10 × Fin 10)))[x.1.val]![x.2.val]!

private theorem first_latin : IsLatinSquare10 first := by
  constructor
  · intro i
    fin_cases i <;> (unfold Function.Bijective Function.Injective Function.Surjective; decide)
  · intro j
    fin_cases j <;> (unfold Function.Bijective Function.Injective Function.Surjective; decide)

private theorem second_latin : IsLatinSquare10 second := by
  constructor
  · intro i
    fin_cases i <;> (unfold Function.Bijective Function.Injective Function.Surjective; decide)
  · intro j
    fin_cases j <;> (unfold Function.Bijective Function.Injective Function.Surjective; decide)

private theorem restore_overlay :
    ∀ x : Fin 10 × Fin 10, restore (first x.1 x.2, second x.1 x.2) = x := by
  rintro ⟨i, j⟩
  revert j
  fin_cases i <;> decide

theorem bose_shrikhande_parker_2mols10_ok : BoseShrikhandeParkerTwoMols10WitnessSpec :=
  ⟨first, second, first_latin, second_latin,
    (show Function.LeftInverse restore _ from restore_overlay).injective⟩

#print axioms bose_shrikhande_parker_2mols10_ok

end ThreeMols10Dag.BoseShrikhandeParkerTwoMols10Witness
