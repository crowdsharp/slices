module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b55-legendre-p4-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Legendre Polynomial `P_4` Sup-Norm on `[-1, 1]`:
    `|P_4(x)| ≤ C` for all `x ∈ [-1, 1]` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |(35 * x ^ 4 - 30 * x ^ 2 + 3) / 8| ≤ C

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro x hlo hhi
  have hs : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ x + 1 by linarith)]
  have hu := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 7 * x ^ 2 + 1 by positivity)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x ^ 2 - 3 / 7)], by nlinarith only [hu]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
