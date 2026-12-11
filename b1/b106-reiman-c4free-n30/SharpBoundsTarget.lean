module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b106-reiman-c4free-n30/ (exclude .lake/) -/


namespace SharpBounds

/-- Reiman C₄-Free Graph Edge Upper Bound on 30 Vertices ≤ C (≤ 88.63) (Reiman (1958) K_{2,2}-free edge upper bound at n = 30). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((30 : ℝ) / 4) * (1 + Real.sqrt ((4 * 30 - 3 : ℕ) : ℝ)) ≤ C

theorem target_bound : target_pred (8863 / 100) := by
  unfold target_pred
  have hs : Real.sqrt ((4 * 30 - 3 : ℕ) : ℝ) ≤ (8113/750 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  linarith only [hs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
