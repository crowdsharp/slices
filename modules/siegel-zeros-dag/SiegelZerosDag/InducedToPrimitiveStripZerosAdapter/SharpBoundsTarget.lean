import SiegelZerosDag.Specs
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

open scoped Classical

namespace SiegelZerosDag.InducedToPrimitiveStripZerosAdapter


theorem induced_to_prim_strip_zero_ok : SiegelZerosDag.Specs.InducedToPrimitiveStripZerosAdapterSpec := by
  intro q _ χ s _ hs0 hs1 hz
  have hs : s ≠ 1 := by
    intro he
    subst s
    simp at hs1
  let ψ := χ.primitiveCharacter
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  refine ⟨χ.conductor, ⟨χ.conductor_ne_zero⟩, ψ, χ.conductor_dvd_level,
    χ.primitiveCharacter_isPrimitive, ?_⟩
  have hEq := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (Or.inr hs)
  rw [show DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ from χ.changeLevel_primitiveCharacter,
    hz] at hEq
  have hprod : (∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hbase : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have hc : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp'.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hbase (neg_lt_zero.mpr hs0)
    have hn : ‖ψ p * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)).trans_lt
        (by rwa [one_mul])
    intro he
    have hv := (sub_eq_zero.mp he).symm
    rw [hv, norm_one] at hn
    exact (lt_irrefl _) hn
  exact (mul_eq_zero.mp hEq.symm).resolve_right hprod

end SiegelZerosDag.InducedToPrimitiveStripZerosAdapter
