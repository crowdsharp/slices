import GardamKaplanskyDag.Specs
import Mathlib.Tactic.Ring

namespace GardamKaplanskyDag.HWGroupAdapter
open GardamKaplanskyDag.Specs

theorem hw_group_axioms_ok : HWGroupAxiomsSpec := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ax, ay, az, ar, as⟩ ⟨bx, by_, bz, br, bs⟩ ⟨cx, cy, cz, cr, cs⟩
    cases ar <;> cases as <;> cases br <;> cases bs <;> cases cr <;> cases cs <;>
      simp [hwMul, hwSgn, hwCarry, bne, HWEl.mk.injEq] <;> ring_nf <;> simp
  · rintro ⟨x, y, z, r, s⟩
    cases r <;> cases s <;> simp [hwOne, hwMul, hwSgn, hwCarry, bne]
  · rintro ⟨x, y, z, r, s⟩
    cases r <;> cases s <;>
      simp [hwOne, hwMul, hwInv, hwSgn, hwCarry, hwInvCarry, bne, HWEl.mk.injEq] <;> ring_nf <;> simp

#print axioms hw_group_axioms_ok
end GardamKaplanskyDag.HWGroupAdapter
