module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/b72-euler-lucky-41-primes/ (exclude .lake/) -/


namespace SharpBounds

/-- Euler's Heegner-163 prime polynomial `n^2 + n + 41` is prime for all `0 ≤ n ≤ C` (`C = 39`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, (n : ℝ) ≤ C → Nat.Prime (n ^ 2 + n + 41)

theorem target_bound : target_pred (39) := by
  intro n hn
  have hh : n ≤ 39 := by exact_mod_cast hn
  interval_cases n <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
