import HilbertTenthRatDag.Specs
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace HilbertTenthRatDag.NonnegativeRationalFourSquaresDiophantineWitness


theorem nonneg_rat_4sq_dioph_ok : HilbertTenthRatDag.Specs.NonnegativeRationalFourSquaresDiophantineWitnessSpec := by
  refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2 -
    MvPolynomial.X 3 ^ 2 - MvPolynomial.X 4 ^ 2, ?_⟩
  intro q
  have ev (y : Fin 4 → ℚ) :
      MvPolynomial.eval (Fin.cons q y)
        ((MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2 -
          MvPolynomial.X 3 ^ 2 - MvPolynomial.X 4 ^ 2 :
            MvPolynomial (Fin 5) ℤ).map (Int.castRingHom ℚ)) =
      q - (y 0)^2 - (y 1)^2 - (y 2)^2 - (y 3)^2 := by
    rw [MvPolynomial.eval_map]
    change (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) (Fin.cons q y)) _ = _
    simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X']
    rfl
  constructor
  · intro hq
    have hn := Rat.num_nonneg.mpr hq
    obtain ⟨a,b,c,d,hs⟩ := Nat.sum_four_squares (q.num.toNat * q.den)
    let y : Fin 4 → ℚ := ![(a:ℚ)/q.den,(b:ℚ)/q.den,(c:ℚ)/q.den,(d:ℚ)/q.den]
    refine ⟨y, ?_⟩
    rw [ev]
    have hsum : (a:ℚ)^2 + (b:ℚ)^2 + (c:ℚ)^2 + (d:ℚ)^2 = (q.num:ℚ)*q.den := by
      have H : (a:ℚ)^2 + (b:ℚ)^2 + (c:ℚ)^2 + (d:ℚ)^2 = (q.num.toNat:ℚ)*q.den := by exact_mod_cast hs
      have hc : (q.num.toNat : ℚ) = (q.num : ℚ) :=
        congrArg (fun x : ℤ => (x : ℚ)) (Int.toNat_of_nonneg hn)
      rwa [hc] at H
    have hd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have ht : (y 0)^2+(y 1)^2+(y 2)^2+(y 3)^2 = q := calc
      _ = ((a:ℚ)^2+(b:ℚ)^2+(c:ℚ)^2+(d:ℚ)^2)/(q.den:ℚ)^2 := by
        change ((a:ℚ)/q.den)^2+((b:ℚ)/q.den)^2+((c:ℚ)/q.den)^2+((d:ℚ)/q.den)^2 = _
        ring
      _ = (q.num:ℚ)/q.den := by rw [hsum]; field_simp
      _ = q := Rat.num_div_den q
    linarith
  · rintro ⟨y,hy⟩
    rw [ev] at hy
    nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg (y 3)]

end HilbertTenthRatDag.NonnegativeRationalFourSquaresDiophantineWitness
