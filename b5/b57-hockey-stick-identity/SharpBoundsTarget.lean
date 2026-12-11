module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b57-hockey-stick-identity/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the Hockey-Stick Identity:
    `∑_{i=r}^n C(i, r) ≤ C · C(n + 1, r + 1)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n r : ℕ,
    ((∑ i ∈ Finset.Icc r n, Nat.choose i r : ℕ) : ℝ) ≤ C * (Nat.choose (n + 1) (r + 1) : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n r
  simp only [one_mul, Nat.sum_Icc_choose, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
