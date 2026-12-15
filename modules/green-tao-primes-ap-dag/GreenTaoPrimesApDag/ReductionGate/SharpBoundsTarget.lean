import GreenTaoPrimesApDag.Specs
namespace GreenTaoPrimesApDag.ReductionGate
open GreenTaoPrimesApDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro lift base relative k N hk
  by_cases h : k = 3
  · subst k
    exact base N
  · obtain ⟨W, b, n₀, r, hW, hr, hn₀, hprime⟩ := relative k N (by omega)
    obtain ⟨a, d, ha, hd, hp⟩ := lift k W b N n₀ r hW hr hn₀ hprime
    have hb : N ≤ W * N + b := by
      calc
        N = 1 * N := (Nat.one_mul N).symm
        _ ≤ W * N := Nat.mul_le_mul_right N hW
        _ ≤ W * N + b := Nat.le_add_right _ _
    exact ⟨a, d, hb.trans ha, hd, hp⟩
#print axioms reduction_gate_ok
end GreenTaoPrimesApDag.ReductionGate
