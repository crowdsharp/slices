module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

public section

namespace SharpBounds

/-- Smallest period-5 sociable number `n ≤ C` under the proper-divisor map `s(m) = σ(m) - m` (`C = 12496` exact). -/
def aliquotSum (m : ℕ) : ℕ := (∑ d ∈ m.divisors, d) - m

def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) ≤ C ∧
    aliquotSum^[5] n = n ∧ aliquotSum n ≠ n ∧ aliquotSum (aliquotSum n) ≠ n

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

set_option maxRecDepth 2048 in
private theorem poulet :
    sigma 1 12496 = 12496 + 14288 ∧ sigma 1 14288 = 14288 + 15472 ∧
    sigma 1 15472 = 15472 + 14536 ∧ sigma 1 14536 = 14536 + 14264 ∧
    sigma 1 14264 = 14264 + 12496 := by
  rw [sigma_scan 12496 124 (by decide) (by decide), sigma_scan 14288 124 (by decide) (by decide),
    sigma_scan 15472 124 (by decide) (by decide), sigma_scan 14536 124 (by decide) (by decide),
    sigma_scan 14264 124 (by decide) (by decide)]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem step {m n : ℕ} (h : sigma 1 m = m+n) : aliquotSum m = n := by
  rw [aliquotSum, ← sigma_one_apply, h, Nat.add_sub_cancel_left]

private theorem orbit (f : ℕ → ℕ) {a b c d e : ℕ}
    (ab : f a = b) (bc : f b = c) (cd : f c = d) (de : f d = e) (ea : f e = a)
    (ba : b ≠ a) (ca : c ≠ a) :
    f^[5] a = a ∧ f a ≠ a ∧ f (f a) ≠ a := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, ab, bc, cd, de, ea,
    ba, ca, ne_eq, not_false_eq_true, and_self]

theorem target_bound : target_pred (12496/1) := by
  obtain ⟨a, b, c, d, e⟩ := poulet
  exact ⟨12496, by decide, by norm_num,
    orbit aliquotSum (step a) (step b) (step c) (step d) (step e) (by decide) (by decide)⟩

end SharpBounds

#print axioms SharpBounds.target_bound
