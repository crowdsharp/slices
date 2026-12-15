import ChevalleyWarningDag.Specs
import Mathlib.FieldTheory.ChevalleyWarning

open scoped Classical

namespace ChevalleyWarningDag.FermatIndicatorZeroCountModPWitness


theorem fermat_ind_chevalley_ok : ChevalleyWarningDag.Specs.FermatIndicatorZeroCountModPWitnessSpec := by
  classical
  intro p n r _ f _ hdeg
  let S := Finset.univ.filter (fun x : Fin n → ZMod p => ∀ j, MvPolynomial.eval x (f j) = 0)
  have hS (x : Fin n → ZMod p) : x ∈ S ↔ ∀ j, MvPolynomial.eval x (f j) = 0 := by simp [S]
  have h := char_dvd_card_solutions_of_fintype_sum_lt p (f := f) (by simpa using hdeg)
  apply Nat.mod_eq_zero_of_dvd
  change p ∣ S.card
  rw [← Fintype.card_of_subtype S hS]
  convert h using 1
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

end ChevalleyWarningDag.FermatIndicatorZeroCountModPWitness
