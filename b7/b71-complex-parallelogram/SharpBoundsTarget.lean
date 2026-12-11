module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b71-complex-parallelogram/ (exclude .lake/) -/


namespace SharpBounds

/-- Complex plane parallelogram law `C * (‖z‖^2 + ‖w‖^2) ≤ ‖z + w‖^2 + ‖z - w‖^2` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ z w : ℂ, C * (‖z‖ ^ 2 + ‖w‖ ^ 2) ≤ ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2

theorem target_bound : target_pred (2) := by
  intro z w
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring_nf
  exact le_rfl

end SharpBounds

#print axioms SharpBounds.target_bound
