module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Wilson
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wi/b59-wilson-theorem/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Wilson's Theorem (`((p-1)! + 1) mod p ≤ C`, exact `C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ((Nat.factorial (p - 1) : ZMod p) + 1 = 0) ∧
    ((((Nat.factorial (p - 1) : ZMod p) + 1).val : ℝ) ≤ C)

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro p hp
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have h : ((Nat.factorial (p - 1) : ZMod p) + 1) = 0 := by
    rw [ZMod.wilsons_lemma] <;> norm_num
  exact ⟨h, by simp only [h, ZMod.val_zero, Nat.cast_zero, le_refl]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
