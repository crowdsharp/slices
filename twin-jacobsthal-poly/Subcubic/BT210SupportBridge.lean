import Subcubic.BT210Support
import Subcubic.Wheel210SelbergSupport

/-! Exact support and summand bridges to the existing Subcubic sieve. -/
namespace Subcubic.Wheel210.BT
open Finset

theorem sieveSupport_210_eq_radicals {W : ℝ} (hW : 0 ≤ W) :
    sieveSupport 210 ⌊W⌋₊ = radicals W := by
  ext n
  rw [mem_sieveSupport, mem_radicals hW, Nat.le_floor_iff hW]
  constructor
  · intro h
    exact ⟨Nat.pos_of_ne_zero h.2.1.ne_zero, h.1, h.2⟩
  · intro h
    exact ⟨h.2.1, h.2.2⟩

theorem sieveUpsilon_210_eq_selbergUpsilon {W : ℝ} (hW : 0 ≤ W) :
    sieveUpsilon (sieveSupport 210 ⌊W⌋₊) = selbergUpsilon W := by
  rw [sieveSupport_210_eq_radicals hW]
  unfold sieveUpsilon selbergUpsilon
  apply sum_congr rfl
  intro n _
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

end Subcubic.Wheel210.BT
