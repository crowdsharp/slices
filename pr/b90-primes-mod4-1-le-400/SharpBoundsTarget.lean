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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b90-primes-mod4-1-le-400/ (exclude .lake/) -/


namespace SharpBounds

/-- Primes p ≡ 1 (mod 4) up to 400 ≥ C (Exact 37) (Exact prime count up to N = 400). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun p => Nat.Prime p ∧ p % 4 = 1) (Finset.Icc 1 400)).card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (37) := by
  unfold target_pred
  let s : Finset ℕ := {5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293, 313, 317, 337, 349, 353, 373, 389, 397}
  have hs : s ⊆ Finset.filter (fun p => Nat.Prime p ∧ p % 4 = 1) (Finset.Icc 1 400) := by
    intro m hm
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num [Finset.mem_filter,Finset.mem_Icc])
  have hc : s.card = 37 := by decide
  have hb := Finset.card_le_card hs
  rw [hc] at hb
  have hr : (37 : ℝ) ≤ ((Finset.filter (fun p => Nat.Prime p ∧ p % 4 = 1) (Finset.Icc 1 400)).card : ℝ) := by exact_mod_cast hb
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
