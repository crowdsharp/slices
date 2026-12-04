import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
namespace JacobsthalFormal

def primeThirtyFloor (n : ℕ) : ℤ :=
  (n:ℤ)+(n/30:ℕ)-(n/2:ℕ)-(n/3:ℕ)-(n/5:ℕ)

theorem primeThirtyFloor_periodic (n : ℕ) : primeThirtyFloor n=primeThirtyFloor (n%30) := by
  unfold primeThirtyFloor
  omega

theorem primeThirtyFloor_bounds (n : ℕ) : 0≤primeThirtyFloor n ∧ primeThirtyFloor n≤1 := by
  rw [primeThirtyFloor_periodic]
  have h : n%30<30 := Nat.mod_lt _ (by decide)
  interval_cases n%30 <;> norm_num [primeThirtyFloor]

theorem primeThirtyFloor_one {n : ℕ} (hn : 1≤n) (hn6 : n<6) : primeThirtyFloor n=1 := by
  interval_cases n <;> norm_num [primeThirtyFloor]

end JacobsthalFormal
