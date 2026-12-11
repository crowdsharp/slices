module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bu/b60-buffon-needle-two-over-pi/ (exclude .lake/) -/


namespace SharpBounds

/-- Buffon's needle crossing probability `2 / π ≥ C` for `L = d`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ L d : ℝ, 0 < L → L = d → C ≤ (2 * L) / (Real.pi * d)

theorem target_bound : target_pred (636619 / 1000000) := by
  unfold target_pred
  intro L d hL he
  subst d
  have hd : Real.pi * L ≠ 0 := mul_ne_zero Real.pi_pos.ne' hL.ne'
  have hr : (2 * L) / (Real.pi * L) = 2 / Real.pi := by
    field_simp [hd, Real.pi_ne_zero, hL.ne']
  rw [hr]
  apply (le_div_iff₀ Real.pi_pos).mpr
  linarith [Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
