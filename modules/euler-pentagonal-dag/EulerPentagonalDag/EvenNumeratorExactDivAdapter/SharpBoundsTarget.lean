import EulerPentagonalDag.Specs
import Mathlib.Tactic.Ring
namespace EulerPentagonalDag.EvenNumeratorExactDivAdapter
open EulerPentagonalDag.Specs
theorem even_numerator_exact_div_ok : EvenNumeratorExactDivAdapterSpec := by
  intro m
  have evenNumerator : (2 : ℤ) ∣ m * (3 * m - 1) := by
    by_cases even : m % 2 = 0
    · have hm : m = 2 * (m / 2) := by omega
      refine ⟨(m / 2) * (3 * m - 1), ?_⟩
      calc
        _ = (2 * (m / 2)) * (3 * m - 1) := congrArg (fun x : ℤ => x * (3 * m - 1)) hm
        _ = _ := by ring
    · have h : 3 * m - 1 = 2 * ((3 * m - 1) / 2) := by omega
      refine ⟨m * ((3 * m - 1) / 2), ?_⟩
      calc
        _ = m * (2 * ((3 * m - 1) / 2)) := congrArg (fun x : ℤ => m * x) h
        _ = _ := by ring
  unfold genPent
  rw [Int.mul_comm, Int.ediv_mul_cancel evenNumerator]
#print axioms even_numerator_exact_div_ok
end EulerPentagonalDag.EvenNumeratorExactDivAdapter
