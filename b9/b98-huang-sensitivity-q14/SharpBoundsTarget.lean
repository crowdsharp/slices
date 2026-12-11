module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hu/b98-huang-sensitivity-q14/ (exclude .lake/) -/


namespace SharpBounds

/-- Huang Sensitivity Bound on Q_{14}: max deg ≥ √14 (≥ 3.741, ⌈√14⌉ = 4) (Huang (2019) induced-subgraph degree bound on the 14-dimensional hypercube Q_14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (14 : ℝ) ∧ (3 : ℝ) ^ 2 < (14 : ℝ) + 1 ∧ (14 : ℝ) ≤ (4 : ℝ) ^ 2

theorem target_bound : target_pred (3741 / 1000) := by
  unfold target_pred
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
