import CondorcetJuryDag.Specs
import Mathlib.Tactic.Linarith
namespace CondorcetJuryDag.ReductionGate
open CondorcetJuryDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro step tail threshold p hlo hhi
  constructor
  · intro m
    apply sub_pos.mp
    rw [step m p]
    have hchoose : (0 : ℝ) < (Nat.choose (2 * m + 1) m : ℝ) := by
      exact_mod_cast (Nat.choose_pos (show m ≤ 2 * m + 1 by omega))
    exact mul_pos (mul_pos (mul_pos hchoose (pow_pos (by linarith) _))
      (pow_pos (sub_pos.mpr hhi) _)) (by linarith)
  · intro ε hε
    obtain ⟨M, hM⟩ := threshold p ε hlo hhi hε
    exact ⟨M, fun m hm => by linarith only [(tail m p hlo hhi).trans (hM m hm)]⟩
#print axioms reduction_gate_ok
end CondorcetJuryDag.ReductionGate
