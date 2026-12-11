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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fo/b53-ford-circle-tangency/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Ford Circle Tangency:
    if `b c - a d = 1`, the squared distance between Ford circle centers `(a/b, 1/(2b²))` and `(c/d, 1/(2d²))`
    equals `C · (1/(2b²) + 1/(2d²))²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (a c : ℤ) (b d : ℕ), 1 ≤ b → 1 ≤ d → (b : ℤ) * c - a * (d : ℤ) = 1 →
    ((c : ℝ) / (d : ℝ) - (a : ℝ) / (b : ℝ)) ^ 2 +
      (1 / (2 * (d : ℝ) ^ 2) - 1 / (2 * (b : ℝ) ^ 2)) ^ 2 ≤
      C * (1 / (2 * (d : ℝ) ^ 2) + 1 / (2 * (b : ℝ) ^ 2)) ^ 2

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro a c b d hb0 hd0 h
  have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hr : (b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ) = 1 := by exact_mod_cast h
  have he : (c : ℝ) / (d : ℝ) - (a : ℝ) / (b : ℝ) = 1 / ((b : ℝ) * (d : ℝ)) := by
    calc
      _ = ((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) / ((b : ℝ) * (d : ℝ)) := by
        field_simp [hb.ne', hd.ne'] <;> ring
      _ = _ := by rw [hr]
  rw [he]
  apply le_of_eq
  field_simp [hb.ne', hd.ne'] <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
