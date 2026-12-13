import ZaunerSicPovmDag.Specs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace ZaunerSicPovmDag.QubitDimTwoTetrahedronSicWitness

private def row (a b c : ℝ) : Fin 2 → ℂ := ![⟨a,0⟩,⟨b,c⟩]

private theorem rowNorm (a b c : ℝ) :
    ‖row a b c 0‖ ^ 2 + ‖row a b c 1‖ ^ 2 = a^2+b^2+c^2 := by
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem rowOverlap (a b c d e f : ℝ) :
    ‖(starRingEnd ℂ (row a b c 0)) * (row d e f 0) +
      (starRingEnd ℂ (row a b c 1)) * (row d e f 1)‖ ^ 2 =
      (a*d+b*e+c*f)^2 + (b*f-c*e)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change
    (a*d - (-0)*0 + (b*e - (-c)*f)) * (a*d - (-0)*0 + (b*e - (-c)*f)) +
    (a*0 + (-0)*d + (b*f + (-c)*e)) * (a*0 + (-0)*d + (b*f + (-c)*e)) = _
  ring
theorem qubit_dim2_sic_ok : ZaunerSicPovmDag.Specs.QubitDimTwoTetrahedronSicWitnessSpec := by
  let r := Real.sqrt (1/3)
  let t := Real.sqrt (1/6)
  let s := Real.sqrt (1/2)
  have hr : r^2 = (1:ℝ)/3 := Real.sq_sqrt (by norm_num)
  have ht : t^2 = (1:ℝ)/6 := Real.sq_sqrt (by norm_num)
  have hs : s^2 = (1:ℝ)/2 := Real.sq_sqrt (by norm_num)
  have hr4 : r^4 = (1:ℝ)/9 := by rw [show r^4 = (r^2)^2 by ring,hr]; norm_num
  have ht4 : t^4 = (1:ℝ)/36 := by rw [show t^4 = (t^2)^2 by ring,ht]; norm_num
  have hs4 : s^4 = (1:ℝ)/4 := by rw [show s^4 = (s^2)^2 by ring,hs]; norm_num
  let V : Fin 4 → Fin 2 → ℂ :=
    ![row 1 0 0, row r (2*t) 0, row r (-t) s, row r (-t) (-s)]
  refine ⟨V,?_⟩
  constructor
  · intro i
    fin_cases i <;> simp [V,rowNorm,Fin.sum_univ_two] <;> ring_nf <;> norm_num [hr,ht,hs]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
      simp [V,rowOverlap,Fin.sum_univ_two] <;> ring_nf <;> norm_num [hr,ht,hs,hr4,ht4,hs4]

end ZaunerSicPovmDag.QubitDimTwoTetrahedronSicWitness
