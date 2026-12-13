import PrimorialPrimesDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum.Prime

namespace PrimorialPrimesDag.Euclid13CompositeAndSmallPrimeClearanceWitness

theorem euclid13_composite_clearance_ok : Specs.Euclid13CompositeAndSmallPrimeClearanceWitnessSpec := by
  have hI : Finset.Icc 2 13 = ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset ℕ) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hP : Specs.primorialUpTo 13 = 30030 := by
    unfold Specs.primorialUpTo
    rw [hI]
    norm_num [Finset.filter_insert, Finset.filter_singleton, Finset.prod_insert]
  refine ⟨?_, ?_⟩
  · rw [hP]
    intro hp
    have hdiv : 59 ∣ 30030 + 1 := ⟨509, by decide⟩
    exact (by decide : 59 ≠ 1 ∧ 59 ≠ 30030 + 1) |>.elim
      (fun h₁ h₂ => ((Nat.dvd_prime hp).mp hdiv).elim h₁ h₂)
  · intro B q hq hB h
    have hqprod : q ∣ Specs.primorialUpTo B :=
      Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le,hB⟩,hq⟩)
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqprod).mpr h)

#print axioms euclid13_composite_clearance_ok
end PrimorialPrimesDag.Euclid13CompositeAndSmallPrimeClearanceWitness
