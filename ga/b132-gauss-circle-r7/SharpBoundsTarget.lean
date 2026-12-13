import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ga/b132-gauss-circle-r7/ (exclude .lake/) -/


namespace SharpBounds

/-- Gauss Circle Lattice Point Count N(7) ≥ C (Exact 149) (Exact lattice points in disk of radius R = 7 (vs πR² ≈ 153.94)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (7 : ℤ) ^ 2)
    ((Finset.Icc (-(7 : ℤ)) 7) ×ˢ (Finset.Icc (-(7 : ℤ)) 7))).card : ℝ)

theorem target_bound : target_pred (149) := by
  unfold target_pred
  have h : (Finset.filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (7 : ℤ) ^ 2)
      ((Finset.Icc (-(7 : ℤ)) 7) ×ˢ (Finset.Icc (-(7 : ℤ)) 7))).card = 149 := by
    decide +kernel
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
