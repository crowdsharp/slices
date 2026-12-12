module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

public section

namespace SharpBounds

/-- Smallest Smaller Member m of a Genuine Amicable Pair (m < n, σ(m) = σ(n) = m + n) (`min {m >= 1 : exists n > m, sigma(m) = m + n and sigma(n) = m + n} = C = 220`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ m n : ℕ, 1 ≤ m → m < n → (m : ℝ) < C → ¬ (ArithmeticFunction.sigma 1 m = m + n ∧ ArithmeticFunction.sigma 1 n = m + n)) ∧ ∃ m n : ℕ, 1 ≤ m ∧ m < n ∧ (m : ℝ) ≤ C ∧ ArithmeticFunction.sigma 1 m = m + n ∧ ArithmeticFunction.sigma 1 n = m + n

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
    have big : b+1 ≤ d := Nat.succ_le_of_lt (lt_of_not_ge fun h =>
      hmiss (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos, h⟩, dvd⟩))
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

private def test (m : ℕ) : Bool :=
  let s := scan m 15
  let n := s - m
  if m < n then decide (n < 31 * 31) && !(scan n 30 == s) else true

private def checkTo : ℕ → Bool
  | 0 => true
  | k+1 => checkTo k && test (k+1)

private theorem checked {m k : ℕ} (hm : 0 < m) (hle : m ≤ k)
    (ok : checkTo k = true) : test m = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [checkTo, Bool.and_eq_true] at ok
    rcases lt_or_eq_of_le hle with h | rfl
    · exact ih (Nat.le_of_lt_succ h) ok.1
    · exact ok.2

set_option maxRecDepth 4096 in
private theorem initial_check : checkTo 219 = true := rfl

private theorem no_smaller (m n : ℕ) (hm : 1 ≤ m) (hlt : m < n) (hm' : m < 220)
    (h : sigma 1 m = m + n ∧ sigma 1 n = m + n) : False := by
  have ok := checked hm (show m ≤ 219 by omega) initial_check
  have hs : scan m 15 = m+n := (sigma_scan m 15 hm (by omega)).symm.trans h.1
  simp only [test, hs, Nat.add_sub_cancel_left, hlt, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at ok
  exact ok.2 ((sigma_scan n 30 (by omega) ok.1).symm.trans h.2)

private theorem first_pair : sigma 1 220 = 220 + 284 ∧ sigma 1 284 = 220 + 284 := by
  rw [sigma_scan 220 15 (by decide) (by decide), sigma_scan 284 16 (by decide) (by decide)]
  exact ⟨rfl, rfl⟩

theorem target_bound : target_pred (220/1) := by
  constructor
  · intro m n hm hlt h
    norm_num at h
    exact no_smaller m n hm hlt (by exact_mod_cast h)
  · exact ⟨220, 284, by decide, by decide, by norm_num, first_pair⟩

end SharpBounds

#print axioms SharpBounds.target_bound
