import CflLaxStabilityDag.Specs
import Mathlib.Tactic.Linarith

namespace CflLaxStabilityDag.AlternatingSawtoothWitness

theorem alternating_sawtooth_instability_ok : Specs.AlternatingSawtoothInstabilityWitnessSpec := by
  intro m r hm hr
  let u : Fin (2 * m) → ℝ := fun j => if (j : ℕ) = 0 then 1 else -1
  let i : Fin (2 * m) := ⟨0, by omega⟩
  refine ⟨u, i, fun j => ?_, ?_⟩
  · by_cases h : (j : ℕ) = 0 <;> simp [u, h]
  · change 1 < |(1 - 2*r) * (if (0 : ℕ) = 0 then 1 else -1) +
      r * (if (0 + 2*m-1) % (2*m) = 0 then 1 else -1) +
      r * (if (0 + 1) % (2*m) = 0 then 1 else -1)|
    have hL : (0 + 2*m-1) % (2*m) ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hR : (0 + 1) % (2*m) ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_left rfl, ite_eq_right hL, ite_eq_right hR]
    exact (lt_abs).2 (Or.inr (by linarith))

#print axioms alternating_sawtooth_instability_ok

end CflLaxStabilityDag.AlternatingSawtoothWitness
