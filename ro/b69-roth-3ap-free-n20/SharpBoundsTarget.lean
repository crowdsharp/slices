module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/b69-roth-3ap-free-n20/ (exclude .lake/) -/


namespace SharpBounds

/-- 3-AP-free subset witness of size `9` in `{1, ..., 20}` (`C = 9`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 20 ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 * y → x = y) ∧
    C ≤ (A.card : ℝ)

theorem target_bound : target_pred (9) := by
  unfold target_pred
  let A : Finset ℕ := {1, 2, 6, 7, 9, 14, 15, 18, 20}
  have hcard : A.card = 9 := by decide
  refine ⟨A, by decide, by decide, ?_⟩
  norm_num [hcard]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
