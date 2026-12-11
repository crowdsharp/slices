import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under eg/b69-egz-zero-sum-n3/ (exclude .lake/) -/


namespace SharpBounds

/-- Erdős–Ginzburg–Ziv at `n = 3`: every `a : Fin 5 → ZMod 3` has a 3-subset with sum `0` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a : Fin 5 → ZMod 3,
    ∃ S : Finset (Fin 5), S.card = 3 ∧ (((∑ i ∈ S, a i).val) : ℝ) ≤ C

set_option maxRecDepth 10000 in
private theorem smallEGZ :
    ∀ a : Fin 5 → ZMod 3, ∃ S : Finset (Fin 5), S.card = 3 ∧ (∑ i ∈ S, a i) = 0 := by
  decide

theorem target_bound : target_pred (0) := by
  intro a
  obtain ⟨S,hS,h0⟩ := smallEGZ a
  exact ⟨S,hS, by simp only [h0, ZMod.val_zero, Nat.cast_zero, le_refl]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
