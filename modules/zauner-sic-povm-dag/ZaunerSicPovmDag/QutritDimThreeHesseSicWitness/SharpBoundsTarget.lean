import ZaunerSicPovmDag.Specs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace ZaunerSicPovmDag.QutritDimThreeHesseSicWitness

private def row (a b c d e f : ℝ) : Fin 3 → ℂ := ![⟨a,b⟩,⟨c,d⟩,⟨e,f⟩]

private theorem rowNorm (a b c d e f : ℝ) :
    (∑ k : Fin 3, ‖row a b c d e f k‖ ^ 2) = a^2+b^2+c^2+d^2+e^2+f^2 := by
  rw [Fin.sum_univ_three]
  change ‖(⟨a,b⟩ : ℂ)‖^2 + ‖(⟨c,d⟩ : ℂ)‖^2 + ‖(⟨e,f⟩ : ℂ)‖^2 = _
  simp only [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem rowOverlap (a b c d e f A B C D E F : ℝ) :
    ‖∑ k : Fin 3, starRingEnd ℂ (row a b c d e f k) * row A B C D E F k‖ ^ 2 =
      (a*A+b*B+c*C+d*D+e*E+f*F)^2 + (a*B-b*A+c*D-d*C+e*F-f*E)^2 := by
  rw [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  change
    ((a*A-(-b)*B)+(c*C-(-d)*D)+(e*E-(-f)*F)) *
      ((a*A-(-b)*B)+(c*C-(-d)*D)+(e*E-(-f)*F)) +
    ((a*B+(-b)*A)+(c*D+(-d)*C)+(e*F+(-f)*E)) *
      ((a*B+(-b)*A)+(c*D+(-d)*C)+(e*F+(-f)*E)) = _
  ring

private noncomputable def hesse (r s : ℝ) : Fin 9 → Fin 3 → ℂ :=
  ![row 0 0 r 0 (-r) 0, row 0 0 r 0 (r/2) s, row 0 0 r 0 (r/2) (-s),
    row (-r) 0 0 0 r 0, row (r/2) s 0 0 r 0, row (r/2) (-s) 0 0 r 0,
    row r 0 (-r) 0 0 0, row r 0 (r/2) s 0 0, row r 0 (r/2) (-s) 0 0]

private theorem hesseNorm (r s : ℝ) (hr : r^2 = 1/2) (hs : s^2 = 3/8) (i : Fin 9) :
    (∑ k : Fin 3, ‖hesse r s i k‖ ^ 2) = 1 := by
  fin_cases i <;> simp [hesse, rowNorm] <;> ring_nf <;> norm_num [hr, hs]

private theorem hesseOverlap (r s : ℝ) (hr : r^2 = 1/2) (hs : s^2 = 3/8)
    (i j : Fin 9) (hij : i ≠ j) :
    ‖∑ k : Fin 3, starRingEnd ℂ (hesse r s i k) * hesse r s j k‖ ^ 2 = 1/4 := by
  have hr4 : r^4 = 1/4 := by rw [show r^4 = (r^2)^2 by ring, hr]; norm_num
  have hs4 : s^4 = 9/64 := by rw [show s^4 = (s^2)^2 by ring, hs]; norm_num
  fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
    simp [hesse, rowOverlap] <;> ring_nf <;> norm_num [hr, hs, hr4, hs4]

theorem qutrit_dim3_sic_ok : ZaunerSicPovmDag.Specs.QutritDimThreeHesseSicWitnessSpec := by
  let r := Real.sqrt (1/2)
  let s := Real.sqrt (3/8)
  have hr : r^2 = (1:ℝ)/2 := Real.sq_sqrt (by norm_num)
  have hs : s^2 = (3:ℝ)/8 := Real.sq_sqrt (by norm_num)
  refine ⟨hesse r s, hesseNorm r s hr hs, ?_⟩
  intro i j hij
  convert hesseOverlap r s hr hs i j hij using 1
  norm_num

end ZaunerSicPovmDag.QutritDimThreeHesseSicWitness
