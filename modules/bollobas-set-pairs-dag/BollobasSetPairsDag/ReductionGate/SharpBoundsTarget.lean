import BollobasSetPairsDag.Specs

open scoped Classical

namespace BollobasSetPairsDag.ReductionGate


theorem reduction_gate_ok : BollobasSetPairsDag.Specs.ReductionGateSpec := by
  classical
  intro hsep hcount hsum N m A B hself hcross
  let E (i : Fin m) := Finset.univ.filter
    (fun π : Equiv.Perm (Fin N) => ∀ a ∈ A i, ∀ b ∈ B i, π a < π b)
  have hdisjoint (i j : Fin m) (hij : i ≠ j) : Disjoint (E i) (E j) := by
    refine Finset.disjoint_left.mpr ?_
    intro π hi hj
    exact hij (hsep N m A B π i j hself hcross (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2)
  have hN : (Nat.factorial N : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero N
  have hfrac (i : Fin m) :
      (1 : ℝ) / (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ) =
        ((E i).card : ℝ) / (Nat.factorial N : ℝ) := by
    have hC : (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega :
        (A i).card ≤ (A i).card + (B i).card)).ne'
    have hmul : ((E i).card : ℝ) * (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ) =
        (Nat.factorial N : ℝ) := by
      exact_mod_cast hcount N (A i) (B i) (hself i)
    exact (div_eq_div_iff hC hN).mpr (by simpa only [one_mul] using hmul.symm)
  simpa only [hfrac] using hsum N m E hdisjoint

end BollobasSetPairsDag.ReductionGate
