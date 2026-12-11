module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/br/b52-brunn-minkowski-z2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sumset Lower Bound in `ℤ × ℤ`:
    for all nonempty `A, B ⊆ ℤ × ℤ`, `|A| + |B| - 1 ≤ C · |A + B|` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Finset (ℤ × ℤ),
    A.Nonempty → B.Nonempty →
    ((A.card + B.card - 1 : ℕ) : ℝ) ≤
      C * (((A ×ˢ B).image (fun q => (q.1.1 + q.2.1, q.1.2 + q.2.2))).card : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro A B hA hB
  rw [one_mul]
  have h := cauchy_davenport_of_isAddTorsionFree hA hB
  have hh : A.card + B.card - 1 ≤ ((A ×ˢ B).image (fun q => (q.1.1 + q.2.1, q.1.2 + q.2.2))).card := h
  exact_mod_cast hh

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
