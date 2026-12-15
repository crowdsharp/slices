import QuantumKleinPinskerDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace QuantumKleinPinskerDag.ReductionGate


theorem reduction_gate_ok : QuantumKleinPinskerDag.Specs.ReductionGateSpec := by
  intro overlap jensen pinsker n U V p q hU hV hp hpsum hqsum
  let M : Fin n → Fin n → ℝ := fun i j => (∑ r : Fin n, U i r * V j r) ^ 2
  let q' : Fin n → ℝ := fun i => ∑ j : Fin n, M i j * q j
  obtain ⟨hrow, hcol⟩ := overlap n U V hU hV
  have hj (i : Fin n) := jensen n (M i) q (fun j => ⟨sq_nonneg _, (hp j).2⟩) (hrow i)
  have hq'sum : (∑ i : Fin n, q' i) = 1 := by
    change (∑ i : Fin n, ∑ j : Fin n, M i j * q j) = 1
    rw [Finset.sum_comm]
    have hcol' (j : Fin n) : (∑ i : Fin n, M i j) = 1 := hcol j
    simp only [← Finset.sum_mul, hcol', one_mul]
    exact hqsum
  refine (pinsker n p q' (fun i => ⟨(hp i).1, (hj i).1⟩) hpsum hq'sum).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi := mul_le_mul_of_nonneg_left (hj i).2 (hp i).1.le
  rw [Finset.mul_sum] at hi
  simp only [q', M, mul_sub, mul_assoc] at *
  exact sub_le_sub_left (by simpa only [mul_assoc] using hi) _

end QuantumKleinPinskerDag.ReductionGate
