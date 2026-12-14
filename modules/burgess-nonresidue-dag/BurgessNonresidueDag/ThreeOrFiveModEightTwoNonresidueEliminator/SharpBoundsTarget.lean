import BurgessNonresidueDag.Specs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Basic

open scoped Classical

namespace BurgessNonresidueDag.ThreeOrFiveModEightTwoNonresidueEliminator


theorem three_five_mod8_burgess_ok : BurgessNonresidueDag.Specs.ThreeOrFiveModEightTwoNonresidueEliminatorSpec := by

  intro p hp hpprime hmod
  let _prime : Fact p.Prime := ⟨hpprime⟩
  have hp2 : p ≠ 2 := by omega
  have hχ : ZMod.χ₈ (p : ZMod 8) = -1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    rcases hmod with h | h <;>
      have ho : p % 2 ≠ 0 := by omega
    all_goals simp [h, ho]
  have hs : legendreSym p 2 = -1 := (legendreSym.at_two hp2).trans hχ
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  intro hm
  have hmZ : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod p)) hm
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using he
  have ho : p % 2 = 1 := by
    rcases hmod with h | h <;> omega
  have he : p / 2 = (p - 1) / 2 := by omega
  have hLeg := legendreSym.eq_pow (p := p) 2
  rw [hs, he] at hLeg
  have bad : (-1 : ZMod p) = 1 := by simpa [hmZ] using hLeg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hv := congrArg (fun x : ZMod m.succ => x.val) bad
  change (-1 : ZMod m.succ).val = (1 : ZMod m.succ).val at hv
  have hm2 : 2 ≤ m := Nat.le_of_succ_le_succ hp
  have hm1 : 1 < m.succ := Nat.lt_of_lt_of_le (by decide : 1 < 3) hp
  rw [ZMod.val_neg_one m, ZMod.val_one_eq_one_mod m.succ, Nat.mod_eq_of_lt hm1] at hv
  omega


end BurgessNonresidueDag.ThreeOrFiveModEightTwoNonresidueEliminator
