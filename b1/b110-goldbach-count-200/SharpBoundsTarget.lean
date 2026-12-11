module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/go/b110-goldbach-count-200/ (exclude .lake/) -/


namespace SharpBounds

/-- Goldbach Prime-Pair Count g(200) ≥ C (Exact 8 pairs) (Exact unordered Goldbach decompositions of 200). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (200 - p)) (Finset.Icc 2 100)).card : ℝ)

theorem target_bound : target_pred (8) := by
  unfold target_pred
  let s : Finset ℕ := {3, 7, 19, 37, 43, 61, 73, 97}
  have hs : s ⊆ Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (200 - p)) (Finset.Icc 2 100) := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter, Finset.mem_Icc]
  have hc : s.card = 8 := by rfl
  have hb := Finset.card_le_card hs
  rw [hc] at hb
  have hr : (8 : ℝ) ≤ ((Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (200 - p)) (Finset.Icc 2 100)).card : ℝ) := by
    exact_mod_cast hb
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
