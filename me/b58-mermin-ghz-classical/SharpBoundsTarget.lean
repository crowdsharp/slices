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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b58-mermin-ghz-classical/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Classical 3-Party Mermin–GHZ Inequality:
    for all `a1, a2, b1, b2, c1, c2 ∈ {-1, 1}`, `|a1 b2 c2 + a2 b1 c2 + a2 b2 c1 - a1 b1 c1| ≤ C` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a1 a2 b1 b2 c1 c2 : ℝ,
    (a1 = 1 ∨ a1 = -1) → (a2 = 1 ∨ a2 = -1) →
    (b1 = 1 ∨ b1 = -1) → (b2 = 1 ∨ b2 = -1) →
    (c1 = 1 ∨ c1 = -1) → (c2 = 1 ∨ c2 = -1) →
    |a1 * b2 * c2 + a2 * b1 * c2 + a2 * b2 * c1 - a1 * b1 * c1| ≤ C

theorem target_bound : target_pred (2) := by
  unfold target_pred
  intro a b c d e f ha hb hc hd he hf
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
