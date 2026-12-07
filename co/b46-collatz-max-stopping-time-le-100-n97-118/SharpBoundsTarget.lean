import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
namespace SharpBounds

/-- Maximum Total Collatz Stopping Time Across 1 ≤ n ≤ 100: σ_∞(97) ≥ C (Exact Peak 118 Steps) (`max_{1 <= n <= 100} min{k : T^k(n) = 1} >= C  (111 -> sharp 118 at n = 97)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n ∈ Finset.Icc 1 100, ∃ k ∈ Finset.Icc 1 200, ∃ f : ℕ → ℕ, f 0 = n ∧ (∀ j ∈ Finset.Icc 0 (k - 1), 1 < f j ∧ f (j + 1) = (if f j % 2 = 0 then f j / 2 else 3 * f j + 1)) ∧ f k = 1 ∧ C ≤ ((k : ℕ) : ℝ)

end SharpBounds
namespace SharpBounds
private def step (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1
private def orbit (n k : ℕ) := Nat.iterate step k n
private theorem orbit_succ (n k : ℕ) : orbit n (k+1) = step (orbit n k) :=
  Function.iterate_succ_apply' step k n
private def reaches : ℕ → ℕ → Bool
  | 0, n => n == 1
  | j+1, n => n == 1 || reaches j (step n)
private theorem reaches_sound (j n : ℕ) (h : reaches j n = true) :
    ∃ k ≤ j, orbit n k = 1 := by
  induction j generalizing n with
  | zero =>
    exact ⟨0, le_rfl, eq_of_beq h⟩
  | succ j ih =>
    by_cases hn : n = 1
    · exact ⟨0, Nat.zero_le _, hn⟩
    · have hh : reaches j (step n) = true := by simpa [reaches,hn] using h
      obtain ⟨k,hk,he⟩ := ih _ hh
      exact ⟨k+1, Nat.succ_le_succ hk, he⟩
set_option maxRecDepth 4000 in
theorem all_reach_one {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 100) :
    ∃ k ≤ 118, orbit n k = 1 := by
  have tab : (List.range 100).all (fun i => reaches 118 (i+1)) = true := by decide
  apply reaches_sound
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact List.all_eq_true.mp tab i (List.mem_range.mpr (by omega))
set_option maxRecDepth 4000 in
theorem target_bound : target_pred 118 := by
  refine ⟨97, by decide, 118, by decide, orbit 97, rfl, ?_, by decide, by norm_num⟩
  intro j hj
  have ht : (List.range 118).all (fun k => decide (1 < orbit 97 k)) = true := by decide
  exact ⟨of_decide_eq_true (List.all_eq_true.mp ht j (List.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega))), orbit_succ 97 j⟩
end SharpBounds
#print axioms SharpBounds.target_bound
