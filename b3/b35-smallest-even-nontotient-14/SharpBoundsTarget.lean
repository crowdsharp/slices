import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sm/b35-smallest-even-nontotient-14/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Smallest Positive Even Nontotient m = 14 (No Positive Integer n Satisfies φ(n) = 14) (`min {m >= 2 even : forall n >= 1, phi(n) != m} = C = 14`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ m : ℕ, 2 ≤ m → m % 2 = 0 → (m : ℝ) < C → ∃ n ∈ Finset.Icc 1 50, Nat.totient n = m) ∧ ∃ m : ℕ, 2 ≤ m ∧ m % 2 = 0 ∧ (m : ℝ) ≤ C ∧ ∀ n : ℕ, 1 ≤ n → Nat.totient n ≠ m

theorem target_bound : target_pred (14) := by
  constructor
  · intro m hm hEven hlt
    have hm' : m < 14 := by exact_mod_cast hlt
    interval_cases m <;> norm_num at hEven
    all_goals
      first
      | refine ⟨3,by decide,?_⟩; decide
      | refine ⟨5,by decide,?_⟩; decide
      | refine ⟨7,by decide,?_⟩; decide
      | refine ⟨16,by decide,?_⟩; decide
      | refine ⟨11,by decide,?_⟩; decide
      | refine ⟨13,by decide,?_⟩; decide
  · refine ⟨14,by decide,by decide,le_rfl,?_⟩
    intro n hn he
    have hfac (p : ℕ) (hp : p ∈ n.factorization.support) : p=2 ∨ p=3 := by
      have hp' : p ∈ n.primeFactors := hp
      have hpr := Nat.prime_of_mem_primeFactors hp'
      have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')
      rw [he,Nat.totient_prime hpr] at hd
      have hle : p-1 ≤ 14 := Nat.le_of_dvd (by decide) hd
      have h₁ := hpr.two_le
      have h₂ : p ≤ 15 := by omega
      interval_cases p
      all_goals norm_num at hd
      all_goals norm_num at hpr
      all_goals norm_num
    have hcop : Nat.Coprime 7 n.totient := by
      rw [Nat.totient_eq_prod_factorization (show n ≠ 0 by omega)]
      apply Nat.Coprime.prod_right
      intro p hp
      rcases hfac p hp with rfl | rfl
      · exact (show Nat.Coprime 7 2 by decide).pow_right _ |>.mul_right (by decide)
      · exact (show Nat.Coprime 7 3 by decide).pow_right _ |>.mul_right (by decide)
    exact (by decide : ¬Nat.Coprime 7 14) (he ▸ hcop)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
