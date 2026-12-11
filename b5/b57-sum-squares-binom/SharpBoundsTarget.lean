module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b57-sum-squares-binom/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sum of Squared Binomials:
    `∑_{k=0}^n C(n, k)² ≤ C · C(2n, n)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, ((∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 : ℕ) : ℝ) ≤ C * (Nat.choose (2 * n) n : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n
  simp only [one_mul, Nat.sum_range_choose_sq, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
