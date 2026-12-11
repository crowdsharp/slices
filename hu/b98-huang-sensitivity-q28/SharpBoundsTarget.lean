module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hu/b98-huang-sensitivity-q28/ (exclude .lake/) -/


namespace SharpBounds

/-- Huang Sensitivity Bound on Q_{28}: max deg ≥ √28 (≥ 5.291, ⌈√28⌉ = 6) (Huang (2019) induced-subgraph degree bound on the 28-dimensional hypercube Q_28). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (28 : ℝ) ∧ (5 : ℝ) ^ 2 < (28 : ℝ) + 1 ∧ (28 : ℝ) ≤ (6 : ℝ) ^ 2

theorem target_bound : target_pred (5291 / 1000) := by
  unfold target_pred
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
