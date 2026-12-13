import GrahamMaxcutApproxDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace GrahamMaxcutApproxDag.DistinctPairHalfCutsIdentityAdapter

theorem distinct_pair_half_cuts_ok : Specs.DistinctPairHalfCutsIdentityAdapterSpec := by
  classical
  intro n u v huv
  let δ (S : Fin n → Bool) : ℕ := if S u ≠ S v then 1 else 0
  let flip (S : Fin n → Bool) (i : Fin n) := if i = u then ! S i else S i
  have hinv : Function.Involutive flip := by
    intro S
    funext i
    by_cases h : i = u <;> simp [flip, h]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨flip, flip, hinv, hinv⟩
  have hperm : (∑ S : Fin n → Bool, δ (flip S)) = ∑ S : Fin n → Bool, δ S :=
    Equiv.sum_comp e δ
  have hflip (S : Fin n → Bool) : δ S + δ (flip S) = 1 := by
    simp only [δ, flip, ite_eq_right huv.symm]
    cases S u <;> cases S v <;> decide
  have hsum : (∑ S : Fin n → Bool, δ S) =
      (Finset.univ.filter (fun S : Fin n → Bool => S u ≠ S v)).card := by
    simp only [δ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
  calc
    _ = 2 * ∑ S : Fin n → Bool, δ S := by rw [hsum]
    _ = ∑ S : Fin n → Bool, (δ S + δ (flip S)) := by
      rw [Finset.sum_add_distrib, hperm]; omega
    _ = ∑ _S : Fin n → Bool, 1 := Finset.sum_congr rfl (fun S _ => hflip S)
    _ = 2 ^ n := by simp

end GrahamMaxcutApproxDag.DistinctPairHalfCutsIdentityAdapter

#print axioms GrahamMaxcutApproxDag.DistinctPairHalfCutsIdentityAdapter.distinct_pair_half_cuts_ok
