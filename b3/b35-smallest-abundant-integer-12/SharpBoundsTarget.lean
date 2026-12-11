import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sm/b35-smallest-abundant-integer-12/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Smallest Abundant Integer n ≥ 1 Satisfying σ(n) > 2n (`min {n >= 1 : sigma(n) > 2*n} = C = 12`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → (n : ℝ) < C → ArithmeticFunction.sigma 1 n ≤ 2 * n) ∧ ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ C ∧ 2 * n < ArithmeticFunction.sigma 1 n

set_option maxRecDepth 5000

open Finset ArithmeticFunction

private def divisorTotal (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => divisorTotal n k + if n % (k+1)=0 then k+1 else 0

private theorem divisorTotal_sum (n k : ℕ) :
    divisorTotal n k = ∑ d ∈ Icc 1 k, if d ∣ n then d else 0 := by
  induction k with
  | zero => norm_num [divisorTotal]
  | succ k ih =>
    rw [divisorTotal, sum_Icc_succ_top (by omega), ih]
    simp only [Nat.dvd_iff_mod_eq_zero]

private theorem divisorTotal_filter (n : ℕ) :
    divisorTotal n n = ((Icc 1 n).filter (fun d => d ∣ n)).sum id := by
  rw [divisorTotal_sum, sum_filter]
  rfl

private theorem divisors_as_filter {n : ℕ} (hn : 0 < n) :
    n.divisors = (Icc 1 n).filter (fun d => d ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,(Nat.le_of_dvd hn h.1)⟩,h.1⟩,
    fun h => ⟨h.2,hn.ne'⟩⟩

private theorem divisorTotal_divisors {n : ℕ} (hn : 0 < n) :
    divisorTotal n n = n.divisors.sum id := by rw [divisors_as_filter hn, divisorTotal_filter]

private theorem proper_as_filter (n : ℕ) :
    n.properDivisors = (Icc 1 (n-1)).filter (fun d => d ∣ n) := by
  ext d
  simp only [Nat.mem_properDivisors, mem_filter, mem_Icc]
  constructor
  · intro h
    have hn : 0 < n := by omega
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,by omega⟩,h.1⟩
  · intro h
    have hn : n ≠ 0 := by omega
    exact ⟨h.2,by omega⟩

theorem target_bound : target_pred (12) := by
  constructor
  · intro n hn hlt
    have hN : n < 12 := by exact_mod_cast hlt
    rw [sigma_one_apply]
    change n.divisors.sum id ≤ 2*n
    rw [← divisorTotal_divisors hn]
    interval_cases n <;> decide +kernel
  · refine ⟨12,by decide,by norm_num,?_⟩
    rw [sigma_one_apply]
    change 2*12 < (12:ℕ).divisors.sum id
    rw [← divisorTotal_divisors (by decide : 0 < 12)]
    decide +kernel

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
