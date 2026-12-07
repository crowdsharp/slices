import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
namespace SharpBounds

/-- Peak Hailstone Excursion max_{0≤k≤111} T^{(k)}(27) ≥ C Along the n = 27 Collatz Trajectory (`max_{0 <= k <= 111} Collatz^k(27) >= C  (4616 -> sharp 9232 = 341.9 * 27)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ orb : ℕ → ℕ, orb 0 = 27 ∧ (∀ k ∈ Finset.Icc 0 110, orb (k + 1) = if orb k % 2 = 0 then orb k / 2 else 3 * orb k + 1) ∧ (∃ k ∈ Finset.Icc 0 111, C ≤ (orb k : ℝ))

end SharpBounds
namespace SharpBounds
private def step (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1
private def orbit (n k : ℕ) := Nat.iterate step k n
private theorem orbit_succ (n k : ℕ) : orbit n (k+1) = step (orbit n k) :=
  Function.iterate_succ_apply' step k n
set_option maxRecDepth 4000 in
theorem peak_upper {k : ℕ} (hk : k ≤ 111) : orbit 27 k ≤ 9232 := by
  have tab : (List.range 112).all (fun j => decide (orbit 27 j ≤ 9232)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp tab k (List.mem_range.mpr (by omega)))
set_option maxRecDepth 4000 in
theorem target_bound : target_pred 9232 := by
  refine ⟨orbit 27, rfl, fun j _ => orbit_succ 27 j, 77, by decide, ?_⟩
  have hp : orbit 27 77 = 9232 := by decide
  rw [hp]
  norm_num
end SharpBounds
#print axioms SharpBounds.target_bound
