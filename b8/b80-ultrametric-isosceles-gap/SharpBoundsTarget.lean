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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ul/b80-ultrametric-isosceles-gap/ (exclude .lake/) -/


namespace SharpBounds

/-- Ultrametric dominance over standard triangle sum: `max a b / (a + b) ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → max a b / (a + b) ≤ C

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro a b ha hb
  apply (div_le_iff₀ (add_pos ha hb)).mpr
  rw [one_mul]
  exact max_le (le_add_of_nonneg_right hb.le) (le_add_of_nonneg_left ha.le)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
