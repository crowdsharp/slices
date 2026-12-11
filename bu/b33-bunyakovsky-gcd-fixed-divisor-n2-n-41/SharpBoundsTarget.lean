module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bu/b33-bunyakovsky-gcd-fixed-divisor-n2-n-41/ (exclude .lake/) -/


namespace SharpBounds

/-- Euler Lucky Trinomial n² + n + 41 Prime Run Length Before First Composite n = C (`min {n >= 0 : not Prime (n^2 + n + 41)} = C = 40`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, (n : ℝ) < C → Nat.Prime (n ^ 2 + n + 41)) ∧ ∃ n : ℕ, (n : ℝ) ≤ C ∧ ¬ Nat.Prime (n ^ 2 + n + 41)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (40) := by
  unfold target_pred
  have primes (n : ℕ) (hn : n < 40) : Nat.Prime (n^2+n+41) := by
    interval_cases n <;> norm_num
  refine ⟨?_,40,by norm_num,by norm_num⟩
  intro n hn
  exact primes n (by exact_mod_cast hn)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
