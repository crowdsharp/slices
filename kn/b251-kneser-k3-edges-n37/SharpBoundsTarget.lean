import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kn/b251-kneser-k3-edges-n37/ (exclude .lake/) -/


namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 37 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 37 3) : ℝ) * ((Nat.choose (37 - 3) 3) : ℝ) / 2)

theorem target_bound : target_pred (23247840) := by
  have hv : Nat.choose 37 3 = 7770 := by decide +kernel
  have hd : Nat.choose (37 - 3) 3 = 5984 := by decide +kernel
  unfold target_pred
  rw [hv, hd]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
