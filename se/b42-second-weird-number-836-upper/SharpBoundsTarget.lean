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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/se/b42-second-weird-number-836-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Second Weird Number n > 70 (Abundant Yet Non-Semiperfect) ≤ C (`min{n > 70 : sigma(n) > 2*n and no S subseteq properDivisors(n) sums to n} <= C  (4030 -> sharp 836)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 70 < n ∧ 2 * n < ((Finset.Icc 1 n).filter (fun d => d ∣ n)).sum id ∧ (∀ S : Finset ℕ, S ⊆ (Finset.Icc 1 (n - 1)).filter (fun d => d ∣ n) → S.sum id ≠ n) ∧ (n : ℝ) ≤ C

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

private theorem no_weird_subset {n gap : ℕ}
    (hP : n.properDivisors.sum id = n+gap) (L : Finset ℕ)
    (hL : ∀ d ∈ n.properDivisors, d ≤ gap → d ∈ L)
    (hSmall : L.sum id < gap) :
    ∀ S ⊆ n.properDivisors, S.sum id ≠ n := by
  intro S hS hEq
  have hh := sum_sdiff (f := id) hS
  change (n.properDivisors \ S).sum id + S.sum id = n.properDivisors.sum id at hh
  rw [hP,hEq] at hh
  have hgap : (n.properDivisors \ S).sum id = gap := by omega
  have hsub : n.properDivisors \ S ⊆ L := by
    intro d hd
    apply hL d (mem_sdiff.mp hd).1
    rw [← hgap]
    exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
  have h := sum_le_sum_of_subset_of_nonneg (f := id) hsub (fun _ _ _ => Nat.zero_le _)
  change (n.properDivisors \ S).sum id ≤ L.sum id at h
  rw [hgap] at h
  omega

theorem target_bound : target_pred (836) := by
  refine ⟨836, by decide, ?_, ?_, by norm_num⟩
  · rw [← divisorTotal_filter]
    decide +kernel
  · rw [← proper_as_filter]
    have hσ : (836:ℕ).properDivisors.sum id = 836+8 := by
      have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 836)
      change (836:ℕ).divisors.sum id = (836:ℕ).properDivisors.sum id+836 at h
      rw [← divisorTotal_divisors (by decide : 0 < 836)] at h
      have hh : divisorTotal 836 836 = 1680 := rfl
      omega
    refine no_weird_subset hσ {1,2,4} ?_ (by decide)
    intro d hd hd8
    obtain ⟨hdiv,hlt⟩ := Nat.mem_properDivisors.mp hd
    have hd0 := Nat.pos_of_dvd_of_pos hdiv (by decide : 0 < 836)
    interval_cases d <;> norm_num at hdiv <;> norm_num [mem_insert,mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
