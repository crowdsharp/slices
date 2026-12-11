module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b59-descartes-sign-deg2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Descartes's Rule of Signs (0 sign changes, deg 2):
    if `a, b, c > 0`, the number of positive roots of `a x² + b x + c = 0` is `≤ C` (exact `0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    ∀ S : Finset ℝ, (∀ x ∈ S, 0 < x ∧ a * x ^ 2 + b * x + c = 0) → (S.card : ℝ) ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro a b c ha hb hc S hS
  have hempty : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hpos,hzero⟩ := hS x hx
    have hVal : 0 < a * x ^ 2 + b * x + c := by positivity
    exact (ne_of_gt hVal) hzero
  simp only [hempty, Finset.card_empty, Nat.cast_zero, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
