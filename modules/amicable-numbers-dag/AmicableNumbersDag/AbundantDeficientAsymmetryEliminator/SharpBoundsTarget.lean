import AmicableNumbersDag.Specs

open scoped Classical

namespace AmicableNumbersDag.AbundantDeficientAsymmetryEliminator


theorem abundant_deficient_amicable_ok : AmicableNumbersDag.Specs.AbundantDeficientAsymmetryEliminatorSpec := by
  intro m n hm hpair
  obtain ⟨hmn, hsumM, hsumN⟩ := hpair
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hp
    rw [hp.divisors, Finset.sum_pair (Ne.symm hp.ne_one)] at hsumM
    simp only [id_eq] at hsumM
    omega
  · intro hp
    rw [hp.divisors, Finset.sum_pair (Ne.symm hp.ne_one)] at hsumN
    simp only [id_eq] at hsumN
    have he : m = 1 := by omega
    subst m
    simp at hsumM
    omega

end AmicableNumbersDag.AbundantDeficientAsymmetryEliminator
