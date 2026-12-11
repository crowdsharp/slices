/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b38-pell-d2-solutions-count-x10000-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Julia Robinson Pell-Tower Solution Count #{(x, y) ∈ ℕ² : y ≥ 1, x ≤ 10,000, x² − 2y² = 1} ≥ C (`|{(x, y) : 1 <= y, x <= 10000, x^2 - 2 * y^2 = 1}| >= C  (exact count = 5: x = 3, 17, 99, 577, 3363)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 10000 ×ˢ Finset.Icc 1 7100).filter (fun xy => xy.1 ^ 2 = 2 * xy.2 ^ 2 + 1)).card : ℕ) : ℝ)

private def solutions : Finset (ℕ × ℕ) := {(3,2),(17,12),(99,70),(577,408),(3363,2378)}

private theorem listed :
    ∀ xy ∈ solutions, (1 ≤ xy.1 ∧ xy.1 ≤ 10000) ∧ (1 ≤ xy.2 ∧ xy.2 ≤ 7100) ∧
      xy.1^2 = 2*xy.2^2+1 := by decide +kernel

private theorem lower_count (X Y : ℕ) (hx : 10000 ≤ X) (hy : 7100 ≤ Y) :
    5 ≤ ((Finset.Icc 1 X ×ˢ Finset.Icc 1 Y).filter
      (fun xy => xy.1^2 = 2*xy.2^2+1)).card := by
  have hc : solutions.card = 5 := by decide +kernel
  rw [← hc]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨h1,h2,h3⟩ := listed w hw
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨Finset.mem_Icc.2 ⟨h1.1,h1.2.trans hx⟩,Finset.mem_Icc.2 ⟨h2.1,h2.2.trans hy⟩⟩,h3⟩

theorem target_bound : target_pred 5 := by
  have h := lower_count 10000 7100 le_rfl le_rfl
  unfold target_pred
  exact_mod_cast h

#print axioms target_bound

end SharpBounds
