import JacobsthalFormal.PrimeCountingExplicitV227

/-! An explicit cross-version interface to the global Brun--Titchmarsh theorem.
`PrimeCountingGlobalBT` is a theorem hypothesis in this
Lean 4.15 project. Its Lean 4.19 source is recorded in the Pass09 handoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section

theorem primeThetaSummatory_le_count_mul_log {x : ℝ} (hx : 2 ≤ x) :
    primeThetaSummatory x ≤ primeCountingReal x * Real.log x := by
  unfold primeThetaSummatory primeCountingReal
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have hpP := (Finset.mem_filter.mp hp).2
  have hpfl : p ≤ ⌊x⌋₊ := by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    omega
  have hpx : (p : ℝ) ≤ x := (show (p : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hpfl).trans (Nat.floor_le (by linarith))
  simpa only [one_mul] using Real.log_le_log (by exact_mod_cast hpP.pos) hpx

end
end JacobsthalFormal
