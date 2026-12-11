module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

public section

namespace SharpBounds

/-- Smallest Odd Amicable Number n ≤ C (Euler 1747 Pair (12,285, 14,595): s(12285) = 14595, s(14595) = 12285) (`min{n odd : m = sigma(n) - n != n and m odd and sigma(m) - m = n} <= C  (20000 -> sharp 12285)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n ∈ Finset.Icc 3 20000, ∃ m ∈ Finset.Icc 3 20000, n % 2 = 1 ∧ m % 2 = 1 ∧ n ≠ m ∧ ((Nat.divisors n).sum id) = n + m ∧ ((Nat.divisors m).sum id) = n + m ∧ ((n : ℕ) : ℝ) ≤ C

open Finset ArithmeticFunction

-- Count a factor pair once and a square root only once.
private def weight (n d : ℕ) : ℕ :=
  (if d ≤ n / d then d else 0) + (if d < n / d then n / d else 0)

private def scan (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => scan n b + if n % (b+1) = 0 then weight n (b+1) else 0

private theorem scan_sum (n b : ℕ) :
    scan n b = ∑ d ∈ Ioc 0 b with d ∣ n, weight n d := by
  rw [sum_filter]
  simp only [Nat.dvd_iff_mod_eq_zero]
  induction b with
  | zero => simp only [scan, Ioc_self, sum_empty]
  | succ b ih => rw [scan, ih, sum_Ioc_succ_top (Nat.zero_le _)]

private theorem sigma_scan (n b : ℕ) (hn : 0 < n) (hb : n < (b+1)*(b+1)) :
    sigma 1 n = scan n b := by
  rw [sigma_one_apply, scan_sum]
  have sub : (Ioc 0 b).filter (fun d => d ∣ n) ⊆ n.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn.ne'⟩
  rw [sum_subset sub (f := weight n) (by
    intro d hd hmiss
    have dvd := (Nat.mem_divisors.mp hd).1
    have pos := Nat.pos_of_mem_divisors hd
    have big : b+1 ≤ d := by
      by_contra h
      exact hmiss (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos, by omega⟩, dvd⟩)
    have lt : n / d < d := (Nat.div_lt_iff_lt_mul pos).mpr
      (hb.trans_le (Nat.mul_le_mul big big))
    simp only [weight, ite_eq_right (not_le.mpr lt), ite_eq_right (not_lt.mpr lt.le), add_zero])]
  let upper (d : ℕ) := if n / d < d then d else 0
  have eq : (∑ d ∈ n.divisors, if d < n / d then n / d else 0) =
      ∑ d ∈ n.divisors, upper d := by
    rw [← Nat.sum_div_divisors n upper]
    refine sum_congr rfl fun d hd => ?_
    dsimp only [upper]
    rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn.ne']
  unfold weight
  rw [sum_add_distrib, eq, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  dsimp only [upper]
  split <;> split <;> omega

private theorem euler_pair : sigma 1 12285 = 12285 + 14595 ∧ sigma 1 14595 = 12285 + 14595 := by
  rw [sigma_scan 12285 110 (by decide) (by decide), sigma_scan 14595 120 (by decide) (by decide)]
  exact ⟨rfl, rfl⟩

theorem target_bound : target_pred (12285/1) := by
  refine ⟨12285, mem_Icc.mpr ⟨by decide, by decide⟩, 14595, mem_Icc.mpr ⟨by decide, by decide⟩,
    rfl, rfl, by decide, ?_, ?_, by norm_num⟩
  · exact (sigma_one_apply 12285).symm.trans euler_pair.1
  · exact (sigma_one_apply 14595).symm.trans euler_pair.2

end SharpBounds

#print axioms SharpBounds.target_bound
