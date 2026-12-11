module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

public section

namespace SharpBounds

/-- Smallest amicable pair `(a, b)` with `a < b`, `σ(a) = a + b`, `σ(b) = a + b`, and `a ≤ C` (`C = 220` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ (a : ℝ) ≤ C ∧
    (∑ d ∈ a.divisors, d) = a + b ∧ (∑ d ∈ b.divisors, d) = a + b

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

private theorem first_pair : sigma 1 220 = 220 + 284 ∧ sigma 1 284 = 220 + 284 := by
  rw [sigma_scan 220 15 (by decide) (by decide), sigma_scan 284 16 (by decide) (by decide)]
  exact ⟨rfl, rfl⟩

theorem target_bound : target_pred (220/1) := by
  refine ⟨220, 284, by decide, by decide, by norm_num, ?_⟩
  rw [← sigma_one_apply, ← sigma_one_apply]
  exact first_pair

end SharpBounds

#print axioms SharpBounds.target_bound
