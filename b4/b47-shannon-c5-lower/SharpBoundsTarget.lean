/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b47-shannon-c5-lower/ (exclude .lake/) -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of an independent set in `C₅ ⊠ C₅` of size `≥ C²`
    certifying Shannon's lower bound `Θ(C₅) ≥ C` (exact `C = √5` via 5 vertices in `C₅²`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∃ S : Finset (ZMod 5 × ZMod 5), C ^ 2 ≤ (S.card : ℝ) ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ¬ ((u.1 = v.1 ∨ u.1 - v.1 = 1 ∨ v.1 - u.1 = 1) ∧
         (u.2 = v.2 ∨ u.2 - v.2 = 1 ∨ v.2 - u.2 = 1))

private def codewords : List (ZMod 5 × ZMod 5) :=
  [(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)]

private abbrev compatible (u v : ZMod 5 × ZMod 5) : Prop :=
  (u.1 = v.1 ∨ u.1 - v.1 = 1 ∨ v.1 - u.1 = 1) ∧
    (u.2 = v.2 ∨ u.2 - v.2 = 1 ∨ v.2 - u.2 = 1)

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (2.236067977499 : ℝ) := by
  have card_eq : codewords.toFinset.card = 5 := by decide
  have checked : codewords.all (fun u => codewords.all (fun v =>
      decide (u = v ∨ ¬ compatible u v))) = true := by
    unfold compatible codewords
    decide
  refine ⟨by norm_num, codewords.toFinset, ?_, ?_⟩
  · rw [card_eq]
    norm_num
  · intro u hu v hv hne
    have hu' := List.mem_toFinset.mp hu
    have hv' := List.mem_toFinset.mp hv
    have hp := List.all_eq_true.mp (List.all_eq_true.mp checked _ hu') _ hv'
    exact Or.resolve_left (of_decide_eq_true hp) hne

#print axioms target_bound

end SharpBounds
