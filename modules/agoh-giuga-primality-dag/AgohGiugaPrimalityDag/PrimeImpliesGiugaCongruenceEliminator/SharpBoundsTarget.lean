import AgohGiugaPrimalityDag.Specs
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.FieldTheory.Finite.Basic

namespace AgohGiugaPrimalityDag.PrimeImpliesGiugaCongruenceEliminator

open Specs

theorem prime_to_giuga_ok : PrimeImpliesGiugaCongruenceEliminatorSpec := by
  intro p hp
  have htwo := hp.two_le
  have hlt : p - 1 < p := by omega
  have hterm : ∀ k ∈ Finset.Icc 1 (p - 1), k ^ (p - 1) ≡ 1 [MOD p] := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    exact Nat.ModEq.pow_card_sub_one_eq_one hp
      ((hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt (hk₂.trans_lt hlt)) (Nat.le_of_dvd hk₁ h))).symm)
  have hs := Nat.ModEq.sum hterm
  have hcount : (Finset.Icc 1 (p - 1)).card = p - 1 := by rw [Nat.card_Icc]; omega
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcount] at hs
  unfold strongGiugaSumMod
  exact Eq.trans hs (Nat.mod_eq_of_lt hlt)

#print axioms prime_to_giuga_ok

end AgohGiugaPrimalityDag.PrimeImpliesGiugaCongruenceEliminator
