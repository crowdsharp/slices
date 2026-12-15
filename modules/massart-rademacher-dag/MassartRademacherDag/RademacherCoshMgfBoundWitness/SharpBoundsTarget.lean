import MassartRademacherDag.Specs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

-- Adapted from CrowdSharp Massart summit record #160 by albenweeks.
namespace MassartRademacherDag.RademacherCoshMgfBoundWitness

theorem rademacher_cosh_mgf_ok : MassartRademacherDag.Specs.RademacherCoshMgfBoundWitnessSpec := by
  intro m a l
  let b := fun (i : Fin m) (s : Bool) => Real.exp (l*(if s then a i else -a i))
  have hf : (∑ σ : Fin m → Bool, Real.exp (l*(∑ i, if σ i then a i else -a i))) =
      ∏ i, ∑ s : Bool, b i s := by
    simp only [Finset.mul_sum, Real.exp_sum]
    have h := Finset.sum_prod_piFinset (ι := Fin m) (Finset.univ : Finset Bool) b
    simpa only [Fintype.piFinset_univ] using h
  rw [hf, show 1/(2:ℝ)^m = ∏ _i : Fin m, (1/2:ℝ) by simp [one_div],
    ← Finset.prod_mul_distrib]
  have hbit (i : Fin m) : (1/2:ℝ)*(∑ s : Bool, b i s) = Real.cosh (l*a i) := by
    rw [Fintype.univ_bool,Real.cosh_eq]
    simp [b,mul_neg,div_eq_mul_inv,mul_comm]
  simp_rw [hbit]
  calc
    _ ≤ ∏ i : Fin m, Real.exp ((l*a i)^2/2) :=
      Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
        (fun i _ => Real.cosh_le_exp_half_sq _)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [mul_pow,← Finset.sum_div,← Finset.mul_sum]

end MassartRademacherDag.RademacherCoshMgfBoundWitness
