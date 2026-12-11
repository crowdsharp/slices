module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/so/b65-sorting-lower-bound-n5/ (exclude .lake/) -/


namespace SharpBounds

/-- Comparison sort decision-tree lower bound at `n = 5`: `Nat.factorial 5 ≤ 2^k → C ≤ k` (`C = 7`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ k : ℕ, Nat.factorial 5 ≤ 2 ^ k → C ≤ (k : ℝ)

theorem target_bound : target_pred (7) := by
  intro k hk
  have h : 7 ≤ k := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ 6 by omega)
    have hy : Nat.factorial 5 ≤ 2^6 := hk.trans hh
    norm_num [Nat.factorial] at hy
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
