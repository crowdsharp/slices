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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/va/b57-vandermonde-convolution/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Vandermonde's Convolution Identity:
    `∑_{k=0}^r C(m, k) C(n, r - k) ≤ C · C(m + n, r)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m n r : ℕ,
    ((∑ k ∈ Finset.range (r + 1), Nat.choose m k * Nat.choose n (r - k) : ℕ) : ℝ) ≤
      C * (Nat.choose (m + n) r : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro m n r
  rw [one_mul]
  have h := Nat.add_choose_eq m n r
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact_mod_cast h.symm.le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
