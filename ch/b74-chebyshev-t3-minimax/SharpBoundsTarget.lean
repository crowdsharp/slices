module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b74-chebyshev-t3-minimax/ (exclude .lake/) -/


namespace SharpBounds

/-- Monic degree-3 Chebyshev minimax error on `[-1, 1]`: `|x^3 - (3/4)*x| ≤ C` (`C = 1/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |x ^ 3 - (3 / 4) * x| ≤ C

theorem target_bound : target_pred (1 / 4) := by
  intro x hl hu
  apply abs_le.mpr
  have h₁ := mul_nonneg (show 0 ≤ 1+x by linarith) (sq_nonneg (x-1/2))
  have h₂ := mul_nonneg (show 0 ≤ 1-x by linarith) (sq_nonneg (x+1/2))
  exact ⟨by nlinarith only [h₁], by nlinarith only [h₂]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
