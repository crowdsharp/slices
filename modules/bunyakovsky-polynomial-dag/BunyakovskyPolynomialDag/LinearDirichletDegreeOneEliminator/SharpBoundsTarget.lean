import BunyakovskyPolynomialDag.Specs
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.Linarith

namespace BunyakovskyPolynomialDag.LinearDirichletDegreeOneEliminator

open Specs Polynomial

/- Adapts the Lean-checked Dirichlet reduction in CrowdSharp field note 639. -/

private theorem positive_leading_prime_values (P : Polynomial ℤ)
    (hP : Irreducible P) (hdeg : P.natDegree = 1) (hA : 0 < P.coeff 1)
    (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ 2 ≤ P.eval (n : ℤ) ∧ Nat.Prime (P.eval (n : ℤ)).natAbs := by
  let A := P.coeff 1
  let B := P.coeff 0
  let q := A.toNat
  have hA' : 0 < A := hA
  have hq : (q : ℤ) = A := Int.toNat_of_nonneg hA'.le
  have hqne : q ≠ 0 := by intro hz; rw [hz, Nat.cast_zero] at hq; omega
  have hForm : P = C A * X + C B := eq_X_add_C_of_natDegree_le_one hdeg.le
  have hprim : P.IsPrimitive := hP.isPrimitive (by rw [hdeg]; decide)
  have hc : IsCoprime B (q : ℤ) := by
    rw [hq,Int.isCoprime_iff_gcd_eq_one]
    let g := Int.gcd B A
    have hd : C (g:ℤ) ∣ P := (C_dvd_iff_dvd_coeff _ _).mpr (fun i => by
      by_cases hi0 : i = 0
      · subst i
        exact Int.gcd_dvd_left B A
      by_cases hi1 : i = 1
      · subst i
        exact Int.gcd_dvd_right B A
      rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
      exact dvd_zero _)
    have hunit := hprim (g : ℤ) hd
    rcases Int.isUnit_iff.mp hunit with h | h <;> omega
  obtain ⟨p,hp,hprime,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (A*(N:ℤ)+B).natAbs hqne hc
  have hb : A*(N:ℤ)+B < (p:ℤ) :=
    Int.le_natAbs.trans_lt (by exact_mod_cast hp)
  obtain ⟨z,hz⟩ := hmod.symm.dvd
  rw [hq] at hz
  have hzN : (N : ℤ) ≤ z := by
    by_contra! hlt
    have hle := mul_le_mul_of_nonneg_left hlt.le hA'.le
    linarith only [hle,hb,hz]
  have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (Nat.cast_nonneg N |>.trans hzN)
  have hEval : P.eval (z.toNat : ℤ) = (p : ℤ) := by
    rw [hForm,hzn]
    simp only [eval_add,eval_mul,eval_C,eval_X]
    linarith only [hz]
  refine ⟨z.toNat, by exact_mod_cast (hzn.symm ▸ hzN), ?_, ?_⟩
  · rw [hEval]
    exact_mod_cast hprime.two_le
  · rw [hEval, Int.natAbs_natCast]
    exact hprime

theorem linear_dirichlet_deg1_bunyakovsky_ok : LinearDirichletDegreeOneEliminatorSpec := by
  intro P hP hdeg hlead _ N
  exact positive_leading_prime_values P hP hdeg (by simpa [leadingCoeff, hdeg] using hlead) N

#print axioms linear_dirichlet_deg1_bunyakovsky_ok

end BunyakovskyPolynomialDag.LinearDirichletDegreeOneEliminator
