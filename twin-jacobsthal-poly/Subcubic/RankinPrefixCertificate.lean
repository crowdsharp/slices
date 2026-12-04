import Subcubic.RankinEulerProduct

/-! A kernel-checkable certificate for the finite Rankin prime prefix.
Every odd integer is assigned either a proper divisor or an integer fifth-
power upper bound. The certificate does not assume completeness of a prime list. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem rankin_term_le_of_integer_certificate {n b S : ℕ} (hn : 0 < n) (hS : 0 < S)
    (h : S^5 ≤ b^5*n^4) : (n : ℝ)^(-(4/5 : ℝ)) ≤ (b : ℝ)/S := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hp : ((n : ℝ)^(4/5 : ℝ))^5 = (n : ℝ)^4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    norm_num
    exact Real.rpow_natCast _ 4
  have hpow : (S : ℝ)^5 ≤ ((b : ℝ)*(n : ℝ)^(4/5 : ℝ))^5 := by
    rw [mul_pow, hp]
    exact_mod_cast h
  have hroot := (pow_le_pow_iff_left₀ (Nat.cast_nonneg S)
    (mul_nonneg (Nat.cast_nonneg b) (Real.rpow_nonneg hnR.le _)) (by decide : 5 ≠ 0)).mp hpow
  rw [Real.rpow_neg hnR.le, inv_eq_one_div]
  exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hnR _) hSR).mpr (by simpa using hroot)

noncomputable def rankinPrefixTerm (n : ℕ) : ℝ :=
  if n.Prime then (n : ℝ)^(-(4/5 : ℝ)) else 0

noncomputable def rankinPrefixBlock (a k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, rankinPrefixTerm (a+2*j)

def rankinPrefixRowCheck (S n : ℕ) (row : ℕ × ℕ) : Bool :=
  if row.1 = 0 then decide (S^5 ≤ row.2^5*n^4)
  else decide (row.2=0 ∧ 1<row.1 ∧ row.1<n ∧ n%row.1=0)

def rankinPrefixRowsCheck (S : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, row::rows => rankinPrefixRowCheck S n row && rankinPrefixRowsCheck S (n+2) rows

def rankinPrefixMass (rows : List (ℕ × ℕ)) : ℕ := (rows.map Prod.snd).sum

theorem rankinPrefixRowCheck_sound {S n : ℕ} {row : ℕ × ℕ} (hS : 0 < S)
    (h : rankinPrefixRowCheck S n row = true) : rankinPrefixTerm n ≤ (row.2 : ℝ)/S := by
  by_cases hzero : row.1=0
  · simp only [rankinPrefixRowCheck, if_pos hzero, decide_eq_true_eq] at h
    by_cases hp : n.Prime
    · rw [rankinPrefixTerm, if_pos hp]
      exact rankin_term_le_of_integer_certificate hp.pos hS h
    · rw [rankinPrefixTerm, if_neg hp]
      positivity
  · simp only [rankinPrefixRowCheck, if_neg hzero, decide_eq_true_eq] at h
    have hnp : ¬ n.Prime := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd row.1 (Nat.dvd_of_mod_eq_zero h.2.2.2) with he | he
      · omega
      · omega
    simp only [rankinPrefixTerm, if_neg hnp, h.1, Nat.cast_zero, zero_div, le_refl]

theorem rankinPrefixBlock_zero (a : ℕ) : rankinPrefixBlock a 0 = 0 := by
  simp [rankinPrefixBlock]

theorem rankinPrefixBlock_succ (a k : ℕ) :
    rankinPrefixBlock a (k+1) = rankinPrefixTerm a + rankinPrefixBlock (a+2) k := by
  simp only [rankinPrefixBlock, Finset.sum_range_succ']
  have he : (fun j : ℕ => rankinPrefixTerm (a+2*(j+1))) =
      (fun j : ℕ => rankinPrefixTerm (a+2+2*j)) := by
    funext j
    congr 1
    omega
  rw [he]
  simp only [mul_zero, add_zero]
  ring

theorem rankinPrefixRowsCheck_sound {S a : ℕ} {rows : List (ℕ × ℕ)} (hS : 0 < S)
    (h : rankinPrefixRowsCheck S a rows = true) :
    rankinPrefixBlock a rows.length ≤ (rankinPrefixMass rows : ℝ)/S := by
  induction rows generalizing a with
  | nil => simp [rankinPrefixMass, rankinPrefixBlock]
  | cons row rows ih =>
    simp only [rankinPrefixRowsCheck, Bool.and_eq_true] at h
    have hr := rankinPrefixRowCheck_sound hS h.1
    have ht := ih h.2
    simp only [List.length_cons, rankinPrefixBlock_succ]
    have hm : rankinPrefixMass (row::rows) = row.2+rankinPrefixMass rows := by
      simp [rankinPrefixMass]
    rw [hm, Nat.cast_add, add_div]
    exact add_le_add hr ht

theorem rankinPrefixBlock_add (a k l : ℕ) :
    rankinPrefixBlock a (k+l) = rankinPrefixBlock a k + rankinPrefixBlock (a+2*k) l := by
  simp only [rankinPrefixBlock, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  omega

theorem rankinPrefixBlock_bound_add {S a k l u v : ℕ}
    (hk : rankinPrefixBlock a k ≤ (u : ℝ)/S)
    (hl : rankinPrefixBlock (a+2*k) l ≤ (v : ℝ)/S) :
    rankinPrefixBlock a (k+l) ≤ ((u+v : ℕ) : ℝ)/S := by
  rw [rankinPrefixBlock_add, Nat.cast_add, add_div]
  exact add_le_add hk hl

end Subcubic
