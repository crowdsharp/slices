import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under a5/b59-a5-order-60-simple/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `|A_5| ≥ C` (exact `60`, smallest non-abelian simple group). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 5
  C ≤ (Fintype.card (alternatingGroup (Fin n)) : ℝ)

theorem target_bound : target_pred (60) := by
  change (60 : ℝ) ≤ (Fintype.card (alternatingGroup (Fin 5)) : ℝ)
  rw [card_alternatingGroup]
  norm_num [Nat.factorial]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
