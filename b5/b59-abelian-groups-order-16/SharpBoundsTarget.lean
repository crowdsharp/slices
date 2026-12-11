module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ab/b59-abelian-groups-order-16/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Number of Abelian Groups of Order 16 (`p(4) = 5 ≥ C`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let inv16 := (Finset.Icc 1 16 ×ˢ (Finset.Icc 1 16 ×ˢ (Finset.Icc 1 16 ×ˢ Finset.Icc 1 16))).filter
    (fun t => t.1 ∣ t.2.1 ∧ t.2.1 ∣ t.2.2.1 ∧ t.2.2.1 ∣ t.2.2.2 ∧ t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = 16)
  C ≤ (inv16.card : ℝ)

theorem target_bound : target_pred (5) := by
  dsimp only [target_pred]
  let w : Finset (ℕ × ℕ × ℕ × ℕ) := {(1, 1, 1, 16), (1, 1, 2, 8), (1, 1, 4, 4), (1, 2, 2, 4), (2, 2, 2, 2)}
  have hw : w.card = 5 := by decide
  have hwle : w ⊆ (Finset.Icc 1 16 ×ˢ (Finset.Icc 1 16 ×ˢ (Finset.Icc 1 16 ×ˢ Finset.Icc 1 16))).filter
      (fun t => t.1 ∣ t.2.1 ∧ t.2.1 ∣ t.2.2.1 ∧ t.2.2.1 ∣ t.2.2.2 ∧ t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = 16) := by
    intro x hx
    simp only [w, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have h := Finset.card_le_card hwle
  rw [hw] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
