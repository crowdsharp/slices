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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/go/b110-goldbach-count-60/ (exclude .lake/) -/


namespace SharpBounds

/-- Goldbach Prime-Pair Count g(60) ≥ C (Exact 6 pairs) (Exact unordered Goldbach decompositions of 60). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (60 - p)) (Finset.Icc 2 30)).card : ℝ)

theorem target_bound : target_pred (6) := by
  unfold target_pred
  let s : Finset ℕ := {7, 13, 17, 19, 23, 29}
  have hs : s ⊆ Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (60 - p)) (Finset.Icc 2 30) := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter, Finset.mem_Icc]
  have hc : s.card = 6 := by rfl
  have hb := Finset.card_le_card hs
  rw [hc] at hb
  have hr : (6 : ℝ) ≤ ((Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (60 - p)) (Finset.Icc 2 30)).card : ℝ) := by
    exact_mod_cast hb
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
