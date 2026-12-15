import GreenTaoPrimesApDag.Specs
import Mathlib.Tactic.Ring
namespace GreenTaoPrimesApDag.WTrickAffineLiftAdapter
open GreenTaoPrimesApDag.Specs
theorem w_trick_affine_lift_ok : WTrickAffineLiftAdapterSpec := by
  intro k W b m start r hW hr hstart hprime
  refine ⟨W * start + b, W * r, Nat.add_le_add_right (Nat.mul_le_mul_left W hstart) b,
    Nat.mul_pos hW hr, ?_⟩
  intro j hj
  have h : W * (start + j * r) + b = (W * start + b) + j * (W * r) := by ring
  exact h ▸ hprime j hj
#print axioms w_trick_affine_lift_ok
end GreenTaoPrimesApDag.WTrickAffineLiftAdapter
