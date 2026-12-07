import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
namespace SharpBounds

/-- Exact Collatz Total Stopping Time σ_∞(27) = 111 Steps (Climbing to Peak 9,232 Before Reaching 1) (`min {k : T^[k](27) = 1 where T(n) = n/2 if even else 3n+1} = C = 111`). -/
def target_pred (C : ℝ) : Prop :=
  (Nat.iterate (fun n => if n % 2 = 0 then n / 2 else 3 * n + 1) 111 27 = 1 ∧ (111 : ℝ) ≤ C) ∧ ∀ k : ℕ, (k : ℝ) < C → k ≤ 110 → Nat.iterate (fun n => if n % 2 = 0 then n / 2 else 3 * n + 1) k 27 ≠ 1

end SharpBounds
namespace SharpBounds
private def step (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1
private def orbit (n k : ℕ) := Nat.iterate step k n
private theorem orbit_succ (n k : ℕ) : orbit n (k+1) = step (orbit n k) :=
  Function.iterate_succ_apply' step k n
set_option maxRecDepth 4000 in
theorem target_bound : target_pred 111 := by
  refine ⟨⟨by decide, le_rfl⟩,?_⟩
  intro k _ hk
  have tab : (List.range 111).all (fun j => decide (orbit 27 j ≠ 1)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp tab k (List.mem_range.mpr (by omega)))
end SharpBounds
#print axioms SharpBounds.target_bound
