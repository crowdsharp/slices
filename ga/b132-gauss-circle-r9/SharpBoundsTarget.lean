import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ga/b132-gauss-circle-r9/ (exclude .lake/) -/


namespace SharpBounds

/-- Gauss Circle Lattice Point Count N(9) ≥ C (Exact 253) (Exact lattice points in disk of radius R = 9 (vs πR² ≈ 254.47)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (9 : ℤ) ^ 2)
    ((Finset.Icc (-(9 : ℤ)) 9) ×ˢ (Finset.Icc (-(9 : ℤ)) 9))).card : ℝ)

theorem target_bound : target_pred (253) := by
  unfold target_pred
  have h : (Finset.filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (9 : ℤ) ^ 2)
      ((Finset.Icc (-(9 : ℤ)) 9) ×ˢ (Finset.Icc (-(9 : ℤ)) 9))).card = 253 := by
    decide +kernel
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
