import LandauN2Plus1Dag.Specs
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace LandauN2Plus1Dag.QuadraticPrimePrefixShard100000


theorem quadratic_prime_prefix_100000_ok : LandauN2Plus1Dag.Specs.QuadraticPrimePrefixShard100000Spec := by

  intro N hN
  refine ⟨100044, by omega, ?_⟩
  change Nat.Prime 10008801937
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck
    (a := 5) (factorization := [(2,4),(3,4),(7,2),(397,2)])
  · intro f hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel


end LandauN2Plus1Dag.QuadraticPrimePrefixShard100000
