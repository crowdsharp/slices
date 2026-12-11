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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/nt/b66-ntru-cyclic-norm-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- NTRU 2-term cyclic convolution norm bound (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ f0 f1 g0 g1 : ℝ,
    (f0 * g0 + f1 * g1) ^ 2 + (f0 * g1 + f1 * g0) ^ 2 ≤ C * (|f0| + |f1|) ^ 2 * (g0 ^ 2 + g1 ^ 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a b c d
  have hab := abs_mul a b
  have hcd := abs_mul c d
  have h₀ : 2 * |c*d| ≤ c^2+d^2 := by
    rw [hcd]
    nlinarith only [sq_nonneg (|c|-|d|),sq_abs c,sq_abs d]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 2*|a*b| by positivity)
  have h₂ := le_abs_self (a*b*(c*d))
  rw [abs_mul (a*b) (c*d)] at h₂
  rw [hab] at h₁ h₂
  nlinarith only [sq_abs a,sq_abs b,h₁,h₂]

end SharpBounds

#print axioms SharpBounds.target_bound
