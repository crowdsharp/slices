import ShamirSecretDag.Specs
import Mathlib.LinearAlgebra.Vandermonde

open scoped Classical

namespace ShamirSecretDag.NonzeroVandermondeWitness


theorem nonzero_vandermonde_bijective_ok : ShamirSecretDag.Specs.NonzeroVandermondeBijectionWitnessSpec := by
  intro p m _ x hnz hx
  let E (a : Fin m → ZMod p) (i : Fin m) := ∑ k : Fin m, a k * (x i) ^ (k.val + 1)
  have hinj : Function.Injective E := by
    intro a b h
    have hz : (fun k => a k - b k) = (0 : Fin m → ZMod p) :=
      Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hx (fun i => by
        have hi := congrFun h i
        change (∑ k : Fin m, a k * (x i) ^ (k.val + 1)) =
          (∑ k : Fin m, b k * (x i) ^ (k.val + 1)) at hi
        simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul] at hi
        simp only [sub_mul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr ((mul_left_inj' (hnz i)).mp hi))
    funext k
    exact sub_eq_zero.mp (congrFun hz k)
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

end ShamirSecretDag.NonzeroVandermondeWitness
