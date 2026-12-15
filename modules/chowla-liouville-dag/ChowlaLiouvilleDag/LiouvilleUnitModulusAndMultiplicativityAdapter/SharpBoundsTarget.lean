import ChowlaLiouvilleDag.Specs
import Mathlib.Algebra.Ring.Commute

namespace ChowlaLiouvilleDag.LiouvilleUnitModulusAndMultiplicativityAdapter

open ChowlaLiouvilleDag.Specs

private theorem sign_eq_pow (n : ℕ) (hn : n ≠ 0) :
    liouvilleSign n = (-1 : ℝ) ^ n.primeFactorsList.length := by
  rw [liouvilleSign, ite_eq_right hn, neg_one_pow_eq_pow_mod_two]
  split_ifs with h
  · simp [h]
  · have h' : n.primeFactorsList.length % 2 = 1 := by omega
    simp [h']

theorem liouville_mult_unit_ok : LiouvilleUnitModulusAndMultiplicativityAdapterSpec := by
  constructor
  · intro n hn
    rw [sign_eq_pow n (by omega), abs_pow]
    simp
  · intro a b ha hb
    have ha' : a ≠ 0 := by omega
    have hb' : b ≠ 0 := by omega
    have hlen : (a * b).primeFactorsList.length =
        a.primeFactorsList.length + b.primeFactorsList.length := by
      simpa only [List.length_append] using (Nat.perm_primeFactorsList_mul ha' hb').length_eq
    rw [sign_eq_pow (a * b) (mul_ne_zero ha' hb'), sign_eq_pow a ha',
      sign_eq_pow b hb', hlen, pow_add]

end ChowlaLiouvilleDag.LiouvilleUnitModulusAndMultiplicativityAdapter

#print axioms ChowlaLiouvilleDag.LiouvilleUnitModulusAndMultiplicativityAdapter.liouville_mult_unit_ok
