import GardamKaplanskyDag.Specs
import Mathlib.Tactic.Ring

namespace GardamKaplanskyDag.HWTorsionFreeGate
open GardamKaplanskyDag.Specs

private def translation (x y z : ℤ) : HWEl := ⟨x, y, z, false, false⟩

private theorem squareStep (g : HWEl) (x y z : ℤ) :
    hwMul (hwMul (translation x y z) g) g =
      translation (x + (hwMul g g).x) (y + (hwMul g g).y) (z + (hwMul g g).z) := by
  rcases g with ⟨gx, gy, gz, r, s⟩
  cases r <;> cases s <;>
    simp [translation, hwMul, hwSgn, hwCarry, bne, HWEl.mk.injEq] <;> ring_nf <;> simp

private theorem evenPower (g : HWEl) (n : ℕ) :
    hwPow g (n + n) = translation
      ((n : ℤ) * (hwMul g g).x) ((n : ℤ) * (hwMul g g).y) ((n : ℤ) * (hwMul g g).z) := by
  induction n with
  | zero => simp [hwPow, translation, hwOne]
  | succ n ih =>
    rw [show n + 1 + (n + 1) = (n + n + 1) + 1 by omega, hwPow, hwPow, ih, squareStep]
    simp only [Nat.cast_succ, translation, HWEl.mk.injEq]
    ring_nf
    simp

private theorem repeatPower (g : HWEl) (n : ℕ) (h : hwPow g n = hwOne) (k : ℕ) :
    hwPow g (n + k) = hwPow g k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ, hwPow, hwPow, ih]

theorem hw_torsion_free_ok : HWTorsionFreeSpec := by
  intro g hg n hn hpow
  have hh := (evenPower g n).symm.trans ((repeatPower g n hpow n).trans hpow)
  have hn₀ : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hx := congrArg HWEl.x hh
  have hy := congrArg HWEl.y hh
  have hz := congrArg HWEl.z hh
  have hx₀ : (hwMul g g).x = 0 := (mul_eq_zero.mp hx).resolve_left hn₀
  have hy₀ : (hwMul g g).y = 0 := (mul_eq_zero.mp hy).resolve_left hn₀
  have hz₀ : (hwMul g g).z = 0 := (mul_eq_zero.mp hz).resolve_left hn₀
  apply hg
  rcases g with ⟨gx, gy, gz, r, s⟩
  cases r <;> cases s <;> simp [hwMul, hwSgn, hwCarry, bne] at hx₀ hy₀ hz₀ <;>
    simp [hwOne, HWEl.mk.injEq] <;> omega

#print axioms hw_torsion_free_ok
end GardamKaplanskyDag.HWTorsionFreeGate
