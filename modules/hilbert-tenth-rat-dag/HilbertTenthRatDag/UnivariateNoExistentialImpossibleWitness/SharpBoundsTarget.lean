import HilbertTenthRatDag.Specs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

open scoped Classical

namespace HilbertTenthRatDag.UnivariateNoExistentialImpossibleWitness


theorem m0_univariate_h10q_imp_ok : HilbertTenthRatDag.Specs.UnivariateNoExistentialImpossibleWitnessSpec := by
  rintro ⟨P,hP⟩
  let F := MvPolynomial.uniqueAlgEquiv ℚ (Fin 1) (P.map (Int.castRingHom ℚ))
  have heval (q : ℚ) (y : Fin 0 → ℚ) :
      F.eval q = MvPolynomial.eval (Fin.cons q y) (P.map (Int.castRingHom ℚ)) := by
    have H := MvPolynomial.eval₂_uniqueAlgEquiv
      (f := P.map (Int.castRingHom ℚ)) (φ := RingHom.id ℚ) (a := Fin.cons q y)
    change F.eval q = _
    have hd : (default : Fin 1) = 0 := Fin.ext (by have ht := (default : Fin 1).isLt; omega)
    simpa only [F, Polynomial.eval₂_id, MvPolynomial.eval₂_id, hd, Fin.cons_zero] using H
  have hint (z : ℤ) : F.IsRoot (z : ℚ) := by
    obtain ⟨y,hy⟩ := (hP (z : ℚ)).mp ⟨z,rfl⟩
    exact (heval _ y).trans hy
  have hinf : Set.Infinite (Set.range (fun z : ℤ => (z : ℚ))) :=
    Set.infinite_range_of_injective Int.cast_injective
  have hz := Polynomial.eq_zero_of_infinite_isRoot F (hinf.mono (by rintro q ⟨z,rfl⟩; exact hint z))
  let y : Fin 0 → ℚ := Fin.elim0
  have hy : MvPolynomial.eval (Fin.cons (1/2 : ℚ) y) (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [← heval, hz, Polynomial.eval_zero]
  obtain ⟨z,hz'⟩ := (hP (1/2)).mpr ⟨y,hy⟩
  have h : (1 : ℚ) = 2 * (z : ℚ) := by linarith
  have H : (1 : ℤ) = 2 * z := by exact_mod_cast h
  omega

end HilbertTenthRatDag.UnivariateNoExistentialImpossibleWitness
