module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b119-birthday-collision-28bit/ (exclude .lake/) -/


namespace SharpBounds

/-- Birthday 50%-Collision Threshold for 28-Bit Hash √(2^{29} ln 2) ≤ C (≈ 19290.7) (50%-probability hash collision sample size for 28-bit digests). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Real.sqrt (2 * ((2 : ℝ) ^ 28) * Real.log 2) ≤ C

theorem target_bound : target_pred (192957 / 10) := by
  unfold target_pred
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · norm_num <;> linarith only [Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
