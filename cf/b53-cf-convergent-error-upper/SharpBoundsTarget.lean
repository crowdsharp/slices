module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cf/b53-cf-convergent-error-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Convergent Bracket Error Upper Bound:
    if `p/q < α < r/s` with `q r - p s = 1` (`q, s ≥ 1`), then `|α - p/q| ≤ C / (q * s)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (p r : ℤ) (q s : ℕ) (α : ℝ),
    1 ≤ q → 1 ≤ s → (q : ℤ) * r - p * (s : ℤ) = 1 →
    (p : ℝ) / (q : ℝ) ≤ α → α ≤ (r : ℝ) / (s : ℝ) →
    |α - (p : ℝ) / (q : ℝ)| ≤ C / ((q : ℝ) * (s : ℝ))

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro p r q s alpha hq0 hs0 h hlo hhi
  have hq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hr : (q : ℝ) * (r : ℝ) - (p : ℝ) * (s : ℝ) = 1 := by exact_mod_cast h
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  calc
    _ ≤ (r : ℝ) / (s : ℝ) - (p : ℝ) / (q : ℝ) := sub_le_sub_right hhi _
    _ = ((q : ℝ) * (r : ℝ) - (p : ℝ) * (s : ℝ)) / ((q : ℝ) * (s : ℝ)) := by
      field_simp [hq.ne', hs.ne'] <;> ring
    _ = _ := by rw [hr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
