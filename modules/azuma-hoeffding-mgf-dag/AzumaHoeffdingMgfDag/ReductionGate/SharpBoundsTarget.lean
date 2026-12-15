import AzumaHoeffdingMgfDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace AzumaHoeffdingMgfDag.ReductionGate


theorem reduction_gate_ok : AzumaHoeffdingMgfDag.Specs.ReductionGateSpec := by
  intro zero chord cosh m p x c s hc hp hmass hmean
  rcases hc.eq_or_lt with hcz | hcpos
  · subst c
    simpa using zero m p x s hp hmass
  · let A := (Real.exp (s * c) + Real.exp (-s * c)) / 2
    let B := (Real.exp (s * c) - Real.exp (-s * c)) / (2 * c)
    have hbound (i : Fin m) : Real.exp (s * x i) ≤ A + x i * B := by
      have h : x i / (2 * c) * (Real.exp (s * c) - Real.exp (-s * c)) = x i * B := by
        dsimp [B]
        simp only [div_eq_mul_inv]
        ring
      simpa only [A, h] using chord (x i) c s hcpos (hp i).2
    calc
      _ ≤ ∑ i : Fin m, p i * (A + x i * B) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hp i).1)
      _ = A := by
        simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
          hmass, hmean, one_mul, zero_mul, add_zero]
      _ ≤ _ := by simpa only [A, neg_mul, mul_pow] using cosh (s * c)

end AzumaHoeffdingMgfDag.ReductionGate
