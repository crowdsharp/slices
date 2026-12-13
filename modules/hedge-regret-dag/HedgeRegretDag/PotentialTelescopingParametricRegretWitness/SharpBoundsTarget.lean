import HedgeRegretDag.Specs
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HedgeRegretDag.PotentialTelescopingParametricRegretWitness

open Finset

/- The finite Hoeffding adapter below is from CrowdSharp lemma record 5455 by albenweeks.
   The potential summation follows CrowdSharp lemma record 1791. -/

open MeasureTheory ProbabilityTheory in
private theorem boundedCGF {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p X : ι → ℝ) (t : ℝ) (hp : ∀ i,0≤p i) (hX : ∀ i,X i ∈ Set.Icc 0 1)
    (h1 : ∑ i,p i=1) : Real.log (∑ i,p i*Real.exp (t*X i)) ≤ t*(∑ i,p i*X i)+t^2/8 := by
  classical
  let P := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),h1,ENNReal.ofReal_one])
  have integ (f : ι → ℝ) : ∫ i,f i ∂P.toMeasure = ∑ i,p i*f i := by
    rw [P.integral_eq_sum]
    simp [P,ENNReal.toReal_ofReal,hp,smul_eq_mul]
  have subG := hasSubgaussianMGF_of_mem_Icc (μ:=P.toMeasure) (X:=X)
    (measurable_of_finite X).aemeasurable (Filter.Eventually.of_forall hX)
  have bound := subG.mgf_le t
  change (∫ i,Real.exp (t*(X i-∫ j,X j ∂P.toMeasure)) ∂P.toMeasure) ≤ _ at bound
  rw [integ,integ] at bound
  let μ := ∑ i,p i*X i
  have fac (i) : p i*Real.exp (t*(X i-μ)) = p i*Real.exp (t*X i)*Real.exp (-(t*μ)) := by
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  change (∑ i,p i*Real.exp (t*(X i-μ))) ≤ _ at bound
  simp only [fac,←Finset.sum_mul] at bound
  norm_num at bound
  have hex : 0 < ∑ i,p i*Real.exp (t*X i) := by
    obtain ⟨i,hi⟩ : ∃ i,0<p i := by
      by_contra! hh
      have hz (i) : p i=0 := le_antisymm (hh i) (hp i)
      simp [hz] at h1
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le) ⟨i,Finset.mem_univ _,mul_pos hi (Real.exp_pos _)⟩
  change Real.log _ ≤ t*μ+t^2/8
  have hh := Real.log_le_log (mul_pos hex (Real.exp_pos _)) bound
  rw [Real.log_mul hex.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp] at hh
  linarith

theorem potential_telescope_hedge_ok : Specs.PotentialTelescopingParametricRegretWitnessSpec := by
  classical
  intro N T losses η hN _ hη hloss w witness
  let Z (t : ℕ) := ∑ i, w t i
  let mean (t : ℕ) := (∑ i, w t i * losses t i) / Z t
  let comparator := ∑ t ∈ range T, losses t witness
  have hw (t i) : 0 < w t i := Real.exp_pos _
  have hZ (t) : 0 < Z t :=
    sum_pos' (fun i _ => (hw t i).le) ⟨witness, mem_univ _, hw t witness⟩
  have hfirst : Z 0 = (N : ℝ) := by simp [Z, w]
  have hlast : -η * comparator ≤ Real.log (Z T) := by
    have hsingle : Real.exp (-η * comparator) ≤ Z T :=
      single_le_sum (fun i _ => (hw T i).le) (mem_univ witness)
    simpa using Real.log_le_log (Real.exp_pos _) hsingle
  have step (t) : Real.log (Z (t + 1)) - Real.log (Z t) ≤ -η * mean t + η ^ 2 / 8 := by
    let p (i : Fin N) := w t i / Z t
    have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw t i).le (hZ t).le
    have hsum : ∑ i, p i = 1 := by
      simp only [p, ← sum_div]
      exact div_self (hZ t).ne'
    have hmean : (∑ i, p i * losses t i) = mean t := by
      simp only [p, mean, div_mul_eq_mul_div, ← sum_div]
    have hupdate (i) : w (t + 1) i = w t i * Real.exp (-η * losses t i) := by
      simp only [w, sum_range_succ, mul_add, Real.exp_add]
    have hratio : (∑ i, p i * Real.exp (-η * losses t i)) = Z (t + 1) / Z t := by
      simp only [p, div_mul_eq_mul_div, ← sum_div, Z, hupdate]
    simpa only [hratio, hmean, neg_sq, Real.log_div (hZ (t + 1)).ne' (hZ t).ne'] using
      (boundedCGF p (losses t) (-η) hp (hloss t) hsum)
  have bound := sum_le_sum (s := range T) (fun t _ => step t)
  rw [sum_range_sub (fun t => Real.log (Z t)), hfirst, sum_add_distrib, ← mul_sum] at bound
  simp only [sum_const, card_range, nsmul_eq_mul] at bound
  change (∑ t ∈ range T, mean t) - comparator ≤ _
  field_simp [hη.ne']
  nlinarith [hlast, bound]

#print axioms potential_telescope_hedge_ok
end HedgeRegretDag.PotentialTelescopingParametricRegretWitness
