import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs

namespace CrowdSharp.Lemmas

/-- Trivial Liouville Summatory Bound |L(N)| ≤ N. -/
noncomputable def lemma_w6_liouville_trivial_bound_spec : Prop :=
  ∀ N : ℕ, |(∑ n ∈ Finset.Icc 1 N, ((-1 : ℤ) ^ (Nat.primeFactorsList n).length))| ≤ (N : ℤ)

theorem target_lemma : lemma_w6_liouville_trivial_bound_spec := by
  intro N
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |(-1 : ℤ) ^ (Nat.primeFactorsList n).length| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [abs_pow, Nat.card_Icc]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
