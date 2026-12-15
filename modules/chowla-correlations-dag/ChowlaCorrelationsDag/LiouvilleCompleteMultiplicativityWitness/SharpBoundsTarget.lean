import ChowlaCorrelationsDag.Specs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Ring.Abs

namespace ChowlaCorrelationsDag.LiouvilleCompleteMultiplicativityWitness

open Specs

theorem liouville_mult_sign_ok : LiouvilleCompleteMultiplicativityWitnessSpec := by
  constructor
  · intro n
    simp [liouvilleSign, abs_pow]
  · intro a b ha hb
    unfold liouvilleSign
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.sum_add_index' (by simp) (by simp), pow_add]

#print axioms liouville_mult_sign_ok

end ChowlaCorrelationsDag.LiouvilleCompleteMultiplicativityWitness
