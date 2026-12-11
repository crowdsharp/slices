module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

public section

open Classical

namespace SharpBounds

/-- Maximum Single-Step Aliquot Expansion Ratio max_{2≤n≤200} s(n) / n ≤ C (`max_{2 <= n <= 200} (sigma(n) - n) / n <= C  (366 / 180 = 61 / 30 = 2.033333... at n = 180)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n ∧ n ≤ 200 → ((((Finset.Icc 1 (n - 1)).filter (fun d => d ∣ n)).sum id : ℕ) : ℝ) ≤ C * (n : ℝ)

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

private theorem proper_eq (m n : ℕ) (hm : 0 < m) (h : sigma 1 m = m+n) :
    (((Icc 1 (m-1)).filter (fun d => d ∣ m)).sum id) = n := by
  have he : (Icc 1 (m-1)).filter (fun d => d ∣ m) = m.properDivisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_properDivisors]
    constructor
    · rintro ⟨⟨_, hd⟩, dvd⟩
      exact ⟨dvd, by omega⟩
    · rintro ⟨dvd, hd⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos dvd hm, by omega⟩, dvd⟩
  rw [he]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  change ∑ d ∈ m.properDivisors, d = n
  omega

private theorem aliquot_scan (m b : ℕ) (hm : 0 < m) (hb : m < (b+1)*(b+1)) :
    (((Icc 1 (m-1)).filter (fun d => d ∣ m)).sum id) = scan m b - m := by
  apply proper_eq m _ hm
  rw [← sigma_scan m b hm hb, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private def test (m : ℕ) : Bool := decide ((scan m 14 - m)*30 ≤ 61*m)

private def checkTo : ℕ → Bool
  | 0 => true
  | k+1 => checkTo k && test (k+1)

private theorem checked {m k : ℕ} (hm : 0 < m) (hle : m ≤ k)
    (ok : checkTo k = true) : test m = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [checkTo, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le hle with h | h
    · exact h.symm ▸ ok.2
    · exact ih (by omega) ok.1

set_option maxRecDepth 4096 in
private theorem initial_check : checkTo 200 = true := rfl

theorem target_bound : target_pred (61/30) := by
  rintro n ⟨lo, hi⟩
  rw [aliquot_scan n 14 (by omega) (by omega), div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  have h := checked (show 0 < n by omega) hi initial_check
  rw [test, decide_eq_true_eq] at h
  exact_mod_cast h

end SharpBounds

#print axioms SharpBounds.target_bound
