module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b52-cauchy-davenport-p7/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Cauchy–Davenport Sumset Inequality in `ℤ/7ℤ`:
    for nonempty `A, B ⊆ ZMod 7`, `min 7 (|A| + |B| - 1) ≤ C · |A + B|` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Finset (ZMod 7),
    A.Nonempty → B.Nonempty →
    (min 7 (A.card + B.card - 1) : ℝ) ≤
      C * (((A ×ˢ B).image (fun q => q.1 + q.2)).card : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro A B hA hB
  rw [one_mul]
  have h := ZMod.cauchy_davenport (p := 7) (by norm_num) hA hB
  have hh : min 7 (A.card + B.card - 1) ≤ ((A ×ˢ B).image (fun q => q.1 + q.2)).card := h
  first
  | exact_mod_cast hh
  | have hu : 1 ≤ A.card + B.card := by have := Finset.one_le_card.mpr hA; omega
    have H : ((min 7 (A.card + B.card - 1) : ℕ) : ℝ) ≤ (((A ×ˢ B).image (fun q => q.1 + q.2)).card : ℝ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub hu] at H
    exact H

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
