module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/b44-polignac-first-odd-composite-miss-905/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Odd Composite Counterexample n ≤ C Not of the Form p + 2^k (p Prime, k ≥ 1): n = 905 (`min{n >= 9 odd composite : forall k >= 1 with 2^k < n, n - 2^k not prime} <= C  (959 -> sharp 905)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n ∈ Finset.Icc 9 1000, n % 2 = 1 ∧ ¬ Nat.Prime n ∧ (∀ k ∈ Finset.Icc 1 10, 2 ^ k < n → ¬ Nat.Prime (n - 2 ^ k)) ∧ ((n : ℕ) : ℝ) ≤ C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (905) := by
  unfold target_pred
  refine ⟨905, by norm_num [Finset.mem_Icc], by norm_num, by norm_num, ?_, by norm_num⟩
  intro k hk hpower
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
  interval_cases k <;> norm_num at hpower <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
