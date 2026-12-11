/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b47-shannon-c7-power3-lower/ (exclude .lake/) -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: independent set in `C₇ ⊠ C₇ ⊠ C₇` of size `≥ C³`
    certifying `Θ(C₇) ≥ C` (exact `33^(1/3) ≈ 3.2075`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∃ S : Finset (ZMod 7 × ZMod 7 × ZMod 7), C ^ 3 ≤ (S.card : ℝ) ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ¬ ((u.1 = v.1 ∨ u.1 - v.1 = 1 ∨ v.1 - u.1 = 1) ∧
         (u.2.1 = v.2.1 ∨ u.2.1 - v.2.1 = 1 ∨ v.2.1 - u.2.1 = 1) ∧
         (u.2.2 = v.2.2 ∨ u.2.2 - v.2.2 = 1 ∨ v.2.2 - u.2.2 = 1))

private def codewords : List (ZMod 7 × ZMod 7 × ZMod 7) :=
  [(0, 0, 4), (0, 1, 2), (0, 3, 1), (0, 5, 0), (0, 6, 2), (1, 0, 6), (1, 2, 4), (1, 2, 6), (1, 4, 3), (1, 4, 5), (2, 0, 1), (2, 2, 1), (2, 4, 0), (2, 6, 4), (3, 1, 3), (3, 1, 5), (3, 3, 3), (3, 3, 5), (3, 5, 2), (3, 6, 6), (4, 0, 1), (4, 2, 0), (4, 4, 0), (4, 5, 4), (5, 1, 3), (5, 1, 5), (5, 3, 2), (5, 5, 2), (5, 6, 6), (6, 1, 0), (6, 3, 4), (6, 3, 6), (6, 5, 4)]

private abbrev compatible (u v : ZMod 7 × ZMod 7 × ZMod 7) : Prop :=
  (u.1 = v.1 ∨ u.1 - v.1 = 1 ∨ v.1 - u.1 = 1) ∧
    (u.2.1 = v.2.1 ∨ u.2.1 - v.2.1 = 1 ∨ v.2.1 - u.2.1 = 1) ∧
    (u.2.2 = v.2.2 ∨ u.2.2 - v.2.2 = 1 ∨ v.2.2 - u.2.2 = 1)

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (3.2075343299 : ℝ) := by
  have card_eq : codewords.toFinset.card = 33 := by decide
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
