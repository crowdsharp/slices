module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bu/b35-bunyakovsky-fixed-divisor-x2-x-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Bunyakovsky Fixed Divisor gcd_{n≥1}(n² + n + 2) = C Obstructing Prime Values (`max {d >= 1 : forall n : N, d | (n^2 + n + 2)} = C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  (∃ d : ℕ, (C ≤ (d : ℝ)) ∧ ∀ n : ℕ, d ∣ (n ^ 2 + n + 2)) ∧ ∀ d : ℕ, (C < (d : ℝ)) → ¬ (∀ n : ℕ, d ∣ (n ^ 2 + n + 2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (2) := by
  unfold target_pred
  constructor
  · refine ⟨2,by norm_num,?_⟩
    intro n
    rw [show n^2+n+2 = n*(n+1)+2 by ring]
    apply dvd_add _ (dvd_refl _)
    have h0 : 2 ∣ n ∨ 2 ∣ n+1 := by omega
    rcases h0 with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  · intro n hn h
    have h0 : n ∣ 2 := by simpa using h 0
    have hn2 : n ≤ 2 := Nat.le_of_dvd (by decide) h0
    have hh : (n:ℝ) ≤ 2 := by exact_mod_cast hn2
    exact (not_lt_of_ge hh) hn

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
