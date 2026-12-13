import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b102-prim-pyth-count-50/ (exclude .lake/) -/


namespace SharpBounds

/-- Primitive Pythagorean Triples With Hypotenuse ≤ 50 ≥ C (Exact 7) (Lehmer density checkpoint P(50) = 7 (vs 50/(2π) ≈ 7.96)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun t : ℕ × ℕ × ℕ => t.1 < t.2.1 ∧ t.2.2 ≤ 50 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2)
    ((Finset.Icc 1 50) ×ˢ ((Finset.Icc 1 50) ×ˢ (Finset.Icc 1 50)))).card : ℝ)

theorem target_bound : target_pred (7) := by
  unfold target_pred
  let witnesses : Finset (ℕ × ℕ × ℕ) := {(3, 4, 5), (5, 12, 13), (7, 24, 25), (8, 15, 17), (9, 40, 41), (12, 35, 37), (20, 21, 29)}
  have hsub : witnesses ⊆ Finset.filter
      (fun t : ℕ × ℕ × ℕ => t.1 < t.2.1 ∧ t.2.2 ≤ 50 ∧
        Nat.Coprime t.1 t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2)
      ((Finset.Icc 1 50) ×ˢ ((Finset.Icc 1 50) ×ˢ (Finset.Icc 1 50))) := by
    intro t ht
    change t ∈ ({(3, 4, 5), (5, 12, 13), (7, 24, 25), (8, 15, 17), (9, 40, 41), (12, 35, 37), (20, 21, 29)} : Finset (ℕ × ℕ × ℕ)) at ht
    fin_cases ht <;> simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] <;> decide +kernel
  have hcard : witnesses.card = 7 := by decide +kernel
  have h := Finset.card_le_card hsub
  rw [hcard] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
