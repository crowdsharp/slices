import KlsIsoperimetricDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace KlsIsoperimetricDag.LinearFunctionalsExactUnitKlsEliminator


theorem linear_func_unit_kls_ok : KlsIsoperimetricDag.Specs.LinearFunctionalsExactUnitKlsEliminatorSpec := by

  intro d K a _hd hc _hvol hcent hcov
  let f (x : Fin d → ℝ) := ∑ j : Fin d, a j * x j
  change (∫ x in K, (f x - (∫ y in K, f y))^2) ≤ _
  let μ : MeasureTheory.Measure (Fin d → ℝ) := MeasureTheory.volume.restrict K
  change ∀ j : Fin d, (∫ x, x j ∂μ) = 0 at hcent
  change ∀ i j : Fin d, (∫ x, x i * x j ∂μ) = (if i = j then 1 else 0) at hcov
  have hInt (j : Fin d) (_ : j ∈ (Finset.univ : Finset (Fin d))) :
      MeasureTheory.Integrable (fun x : Fin d → ℝ => a j * x j) μ :=
    ContinuousOn.integrableOn_compact hc (by fun_prop)
  have hMean : (∫ x in K, f x) = 0 := by
    change (∫ x in K, ∑ j : Fin d, a j * x j) = 0
    rw [MeasureTheory.integral_finsetSum _ hInt]
    simp only [MeasureTheory.integral_const_mul, hcent, mul_zero, Finset.sum_const_zero]
  rw [hMean]
  simp only [sub_zero]
  have hPoint (x : Fin d → ℝ) :
      f x^2 = ∑ p : Fin d × Fin d, (a p.1 * a p.2) * (x p.1 * x p.2) := by
    change (∑ j : Fin d, a j * x j)^2 = _
    rw [pow_two, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hIntPair (p : Fin d × Fin d) (_ : p ∈ Finset.univ) :
      MeasureTheory.Integrable
        (fun x : Fin d → ℝ => (a p.1 * a p.2) * (x p.1 * x p.2)) μ :=
    ContinuousOn.integrableOn_compact hc (by fun_prop)
  have hSq :
      (∫ x in K, f x^2) = ∑ j : Fin d, (a j)^2 := by
    simp_rw [hPoint]
    rw [MeasureTheory.integral_finsetSum _ hIntPair, Fintype.sum_prod_type]
    simp only [MeasureTheory.integral_const_mul, hcov]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ hne
      simp [Ne.symm hne]
    · simp
  exact hSq.le


end KlsIsoperimetricDag.LinearFunctionalsExactUnitKlsEliminator
