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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b68-rayleigh-quotient-diag2/ (exclude .lake/) -/


namespace SharpBounds

/-- Rayleigh quotient upper bound on `diag(λ1, λ2)`: `(λ1*x^2 + λ2*y^2)/(x^2 + y^2) ≤ C * max λ1 λ2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ l1 l2 x y : ℝ, 0 ≤ l1 → 0 ≤ l2 → 0 < x^2 + y^2 →
    (l1 * x^2 + l2 * y^2) / (x^2 + y^2) ≤ C * max l1 l2

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro a b x y _ _ hxy
  rw [one_mul]
  apply (div_le_iff₀ hxy).mpr
  have hx := mul_le_mul_of_nonneg_right (le_max_left a b) (sq_nonneg x)
  have hy := mul_le_mul_of_nonneg_right (le_max_right a b) (sq_nonneg y)
  nlinarith only [hx, hy]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
