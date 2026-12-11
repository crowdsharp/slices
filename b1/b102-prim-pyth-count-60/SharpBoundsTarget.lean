module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b102-prim-pyth-count-60/ (exclude .lake/) -/


namespace SharpBounds

/-- Primitive Pythagorean Triples With Hypotenuse ≤ 60 ≥ C (Exact 8) (Lehmer density checkpoint P(60) = 8 (vs 60/(2π) ≈ 9.55)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun t : ℕ × ℕ × ℕ => t.1 < t.2.1 ∧ t.2.2 ≤ 60 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2)
    ((Finset.Icc 1 60) ×ˢ ((Finset.Icc 1 60) ×ˢ (Finset.Icc 1 60)))).card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (8) := by
  unfold target_pred
  let s : Finset (ℕ × ℕ × ℕ) := {(3,4,5), (5,12,13), (7,24,25), (8,15,17), (9,40,41), (12,35,37), (20,21,29), (28,45,53)}
  have hs : s ⊆ (Finset.filter (fun t : ℕ × ℕ × ℕ => t.1 < t.2.1 ∧ t.2.2 ≤ 60 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2)
      ((Finset.Icc 1 60) ×ˢ ((Finset.Icc 1 60) ×ˢ (Finset.Icc 1 60)))) := by
    intro t ht
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.Coprime]
  have hc : s.card = 8 := by decide
  have hb := Finset.card_le_card hs
  rw [hc] at hb
  have hr : (8 : ℝ) ≤ ((Finset.filter (fun t : ℕ × ℕ × ℕ => t.1 < t.2.1 ∧ t.2.2 ≤ 60 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2)
      ((Finset.Icc 1 60) ×ˢ ((Finset.Icc 1 60) ×ˢ (Finset.Icc 1 60)))).card : ℝ) := by exact_mod_cast hb
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
