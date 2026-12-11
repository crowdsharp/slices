module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/rs/b65-rsa-totient-5-11/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact RSA decryption identity on `ZMod 55` with `e = 3, d = 27`: `∀ m : ZMod 55, ((m^81 - m).val : ℝ) ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m : ZMod 55, (((m ^ 81 - m).val) : ℝ) ≤ C

theorem target_bound : target_pred (0) := by
  intro m
  have h : ∀ t : ZMod 55, (t^81-t).val = 0 := by decide
  norm_num only [h m, Nat.cast_zero, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
