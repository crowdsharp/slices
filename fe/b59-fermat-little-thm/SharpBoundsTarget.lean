module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/b59-fermat-little-thm/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Fermat's Little Theorem (`(a^p - a) mod p ≤ C`, exact `C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (p : ℕ) (a : ZMod p), Nat.Prime p →
    a ^ p = a ∧ (((a ^ p - a).val : ℝ) ≤ C)

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro p a hp
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have h := ZMod.pow_card a
  exact ⟨h, by simp only [h, sub_self, ZMod.val_zero, Nat.cast_zero, le_refl]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
