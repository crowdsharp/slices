module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

public section

open Classical

namespace SharpBounds

/-- Smallest Member n₁ ≤ C of Poulet's Period-5 Sociable Aliquot Cycle (12496 → … → 12496) (`min{n1 : distinct (n1..n5) with s(n_i) = n_{i+1} (mod 5)} <= C  (14316 -> sharp 12496)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n1 n2 n3 n4 n5 : ℕ, n1 < n2 ∧ n1 < n3 ∧ n1 < n4 ∧ n1 < n5 ∧ ((Finset.Icc 1 (n1 - 1)).filter (fun d => d ∣ n1)).sum id = n2 ∧ ((Finset.Icc 1 (n2 - 1)).filter (fun d => d ∣ n2)).sum id = n3 ∧ ((Finset.Icc 1 (n3 - 1)).filter (fun d => d ∣ n3)).sum id = n4 ∧ ((Finset.Icc 1 (n4 - 1)).filter (fun d => d ∣ n4)).sum id = n5 ∧ ((Finset.Icc 1 (n5 - 1)).filter (fun d => d ∣ n5)).sum id = n1 ∧ (n1 : ℝ) ≤ C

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

set_option maxRecDepth 2048 in
private theorem poulet :
    sigma 1 12496 = 12496 + 14288 ∧ sigma 1 14288 = 14288 + 15472 ∧
    sigma 1 15472 = 15472 + 14536 ∧ sigma 1 14536 = 14536 + 14264 ∧
    sigma 1 14264 = 14264 + 12496 := by
  rw [sigma_scan 12496 124 (by decide) (by decide), sigma_scan 14288 124 (by decide) (by decide),
    sigma_scan 15472 124 (by decide) (by decide), sigma_scan 14536 124 (by decide) (by decide),
    sigma_scan 14264 124 (by decide) (by decide)]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem target_bound : target_pred (12496/1) := by
  obtain ⟨a, b, c, d, e⟩ := poulet
  exact ⟨12496, 14288, 15472, 14536, 14264, by decide, by decide, by decide, by decide,
    proper_eq _ _ (by decide) a, proper_eq _ _ (by decide) b, proper_eq _ _ (by decide) c,
    proper_eq _ _ (by decide) d, proper_eq _ _ (by decide) e, by norm_num⟩

end SharpBounds

#print axioms SharpBounds.target_bound
