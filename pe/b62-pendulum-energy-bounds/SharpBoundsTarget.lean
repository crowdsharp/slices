module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b62-pendulum-energy-bounds/ (exclude .lake/) -/


namespace SharpBounds

/-- Pendulum potential upper bound: `1 - cos θ ≤ C * θ^2` for all `θ : ℝ` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ θ : ℝ, 1 - Real.cos θ ≤ C * θ ^ 2

theorem target_bound : target_pred (1 / 2) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro θ
  linarith only [Real.one_sub_sq_div_two_le_cos (x := θ)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
