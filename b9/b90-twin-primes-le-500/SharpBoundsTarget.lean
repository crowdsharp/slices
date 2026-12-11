module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tw/b90-twin-primes-le-500/ (exclude .lake/) -/


namespace SharpBounds

/-- Twin Prime Pair Count ≤ 500 ≥ C (Exact 24) (Exact prime count up to N = 500). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2) ∧ p + 2 ≤ 500) (Finset.Icc 1 500)).card : ℝ)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (24) := by
  unfold target_pred
  let s : Finset ℕ := {3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461}
  have hs : s ⊆ Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2) ∧ p + 2 ≤ 500) (Finset.Icc 1 500) := by
    intro m hm
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num [Finset.mem_filter, Finset.mem_Icc])
  have hc : s.card = 24 := by decide
  have hb := Finset.card_le_card hs
  rw [hc] at hb
  have hr : (24 : ℝ) ≤ ((Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2) ∧ p + 2 ≤ 500) (Finset.Icc 1 500)).card : ℝ) := by exact_mod_cast hb
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
