import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under k1/b77-k1-z-order/ (exclude .lake/) -/


namespace SharpBounds

/-- Cardinality of `K₁(ℤ) ≅ ℤˣ`: `Fintype.card ℤˣ = 2 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := Fintype.card ℤˣ
  C ≤ (n : ℝ)

theorem target_bound : target_pred (2) := by
  unfold target_pred
  rw [Fintype.card_units_int]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
