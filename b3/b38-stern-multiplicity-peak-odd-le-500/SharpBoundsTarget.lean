module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b38-stern-multiplicity-peak-odd-le-500/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Maximum Stern Representation Multiplicity max_{9≤n≤500 odd} #{b ≥ 1 : n − 2b² Prime} ≥ C (`max_{9 <= n <= 500 odd} |{b >= 1 : 2*b^2 < n and n - 2*b^2 prime}| >= C  (exact peak = 12 at n = 481)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 9 ≤ n ∧ n ≤ 500 ∧ n % 2 = 1 ∧ C ≤ ((((Finset.Icc 1 16).filter (fun b => 2 * b ^ 2 < n ∧ Nat.Prime (n - 2 * b ^ 2))).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (12) := by
  unfold target_pred
  refine ⟨481, by norm_num, by norm_num, by norm_num, ?_⟩
  let s : Finset ℕ := {1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15}
  have hs : s ⊆ (Finset.Icc 1 16).filter (fun b => 2 * b ^ 2 < 481 ∧ Nat.Prime (481 - 2 * b ^ 2)) := by
    intro m hm
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num [Finset.mem_filter, Finset.mem_Icc])
  have hc : s.card = 12 := by decide
  have hb := Finset.card_le_card hs
  rw [hc] at hb
  have hr : (12 : ℝ) ≤ (((Finset.Icc 1 16).filter (fun b => 2 * b ^ 2 < 481 ∧ Nat.Prime (481 - 2 * b ^ 2))).card : ℝ) := by exact_mod_cast hb
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
