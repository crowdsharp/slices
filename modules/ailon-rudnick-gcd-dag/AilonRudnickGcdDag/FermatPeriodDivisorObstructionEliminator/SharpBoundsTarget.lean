import AilonRudnickGcdDag.Specs
import Mathlib.FieldTheory.Finite.Basic

open scoped Classical

namespace AilonRudnickGcdDag.FermatPeriodDivisorObstructionEliminator


theorem fermat_period_obstruction_ok : AilonRudnickGcdDag.Specs.FermatPeriodDivisorObstructionEliminatorSpec := by
  intro n p _ hp hp5 hperiod hcop
  have lemmaBase (a : ℕ) (h1 : 1 < a) (hsmall : a < p) : p ∣ a ^ n - 1 := by
    have hco : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr (fun hd =>
      (not_lt_of_ge (Nat.le_of_dvd (by omega) hd)) hsmall)).symm
    have hfirst : p ∣ a ^ (p - 1) - 1 :=
      Nat.dvd_iff_mod_eq_zero.mpr (Nat.pow_card_sub_one_sub_one_mod_card hp hco)
    exact hfirst.trans ((Nat.pow_sub_one_dvd_pow_sub_one_iff h1).mpr hperiod)
  have hd := Nat.dvd_gcd (lemmaBase 2 (by omega) (by omega)) (lemmaBase 3 (by omega) (by omega))
  rw [hcop.gcd_eq_one] at hd
  have hp1 := Nat.dvd_one.mp hd
  omega

end AilonRudnickGcdDag.FermatPeriodDivisorObstructionEliminator
