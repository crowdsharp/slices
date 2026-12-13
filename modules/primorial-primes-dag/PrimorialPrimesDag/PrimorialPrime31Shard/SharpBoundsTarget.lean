import PrimorialPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality.Lucas

namespace PrimorialPrimesDag.PrimorialPrime31Shard

theorem primorial_prime_31_ok : Specs.PrimorialPrime31ShardSpec := by
  refine ⟨by norm_num, ?_⟩
  have hI : Finset.Icc 2 31 = ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31} : Finset ℕ) := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  have hP : Specs.primorialUpTo 31 = 200560490130 := by
    unfold Specs.primorialUpTo
    rw [hI]
    norm_num [Finset.filter_insert,Finset.filter_singleton,Finset.prod_insert]
  rw [hP]
  have cert : Nat.Prime 200560490131 := by
    apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 34)
      (factorization := [(2,1),(3,1),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1)])
    · intro f hf
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · decide +kernel
  exact cert

#print axioms primorial_prime_31_ok
end PrimorialPrimesDag.PrimorialPrime31Shard
