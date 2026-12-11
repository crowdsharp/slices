module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b68-reverse-triangle-norm/ (exclude .lake/) -/


namespace SharpBounds

/-- Reverse triangle inequality for Euclidean norm on `Fin n → ℝ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (x y : Fin n → ℝ),
    |Real.sqrt (∑ i : Fin n, (x i) ^ 2) - Real.sqrt (∑ i : Fin n, (y i) ^ 2)| ≤
      C * Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n x y
  let X : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let Y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  simpa only [one_mul, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, X, Y,
    PiLp.sub_apply, WithLp.ofLp_toLp] using abs_norm_sub_norm_le X Y

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
