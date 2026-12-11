module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gu/b117-gutman-energy-k11/ (exclude .lake/) -/


namespace SharpBounds

/-- Gutman Spectral Graph Energy E(K_{11}) = 2(11-1) ≥ C (Exact 20) (Sum of absolute adjacency eigenvalues of K_11 (with McClelland √(2nm) check)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((2 * (11 - 1) : ℕ) : ℝ) ∧ ((2 * (11 - 1) : ℕ) : ℝ) ≤ Real.sqrt (2 * (11 : ℝ) * (Nat.choose 11 2 : ℝ))

theorem target_bound : target_pred (19) := by
  unfold target_pred
  constructor
  · norm_num
  · apply Real.le_sqrt_of_sq_le
    norm_num [Nat.choose]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
