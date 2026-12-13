import TotientSummatoryDag.Specs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace TotientSummatoryDag.TriangularTotientEnvelopeWitness


theorem triangular_totient_envelope_ok : TotientSummatoryDag.Specs.TriangularTotientEnvelopeWitnessSpec := by
  intro N hN
  have small : ({1,2} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have full : Finset.Icc 1 N ⊆ Finset.range (N+1) := by
    intro i hi
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
  constructor
  · have hs := Finset.sum_le_sum_of_subset (f := Nat.totient) small
    simpa using hs
  · have hsum : (Finset.Icc 1 N).sum Nat.totient ≤ (Finset.range (N+1)).sum id :=
      (Finset.sum_le_sum (fun i _ => Nat.totient_le i)).trans
        (Finset.sum_le_sum_of_subset full)
    have ht := Nat.mul_le_mul_left 2 hsum
    have htri := Finset.sum_range_id_mul_two (N+1)
    change (Finset.range (N+1)).sum id * 2 = _ at htri
    rw [Nat.mul_comm 2 ((Finset.range (N+1)).sum id), htri] at ht
    simpa [Nat.mul_comm] using ht

end TotientSummatoryDag.TriangularTotientEnvelopeWitness
