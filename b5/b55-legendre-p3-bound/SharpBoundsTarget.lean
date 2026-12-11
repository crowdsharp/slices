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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b55-legendre-p3-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Legendre Polynomial `P_3` Sup-Norm on `[-1, 1]`:
    `|P_3(x)| ≤ C` for all `x ∈ [-1, 1]` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |(5 * x ^ 3 - 3 * x) / 2| ≤ C

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro x hlo hhi
  have hl : 0 ≤ (1 + x) * (5 * x ^ 2 - 5 * x + 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x - 1 / 2)])
  have hu : 0 ≤ (1 - x) * (5 * x ^ 2 + 5 * x + 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x + 1 / 2)])
  exact abs_le.mpr ⟨by nlinarith only [hl], by nlinarith only [hu]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
