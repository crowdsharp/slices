import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — KLS Isotropic Convex Lipschitz Variance Dimension Exponent (Var_K(f) ≤ 4(d + 1)^{2C} L²) (`kls-isotropic-lipschitz-dim-exponent`):
    Dimension exponent C in Var_K(f) ≤ 4(d + 1)^{2C} L² for isotropic convex bodies in ℝ^d. -/
def KlsIsotropicLipschitzDimExponentBound (C : ℝ) : Prop :=
  ∀ (d : ℕ) (K : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (L : ℝ),
    1 ≤ d → 0 ≤ L → IsCompact K → Convex ℝ K →
    (MeasureTheory.volume K).toReal = 1 →
    (∀ j : Fin d, (∫ x in K, x j) = 0) →
    (∀ i j : Fin d, (∫ x in K, x i * x j) = (if i = j then 1 else 0)) →
    (∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ L * Real.sqrt (∑ j : Fin d, (x j - y j) ^ 2)) →
    (∫ x in K, (f x - (∫ y in K, f y)) ^ 2) ≤ 4 * (((d : ℝ) + 1) ^ (2 * C)) * (L ^ 2)

end SharpBounds

namespace SharpBounds

open MeasureTheory
set_option maxHeartbeats 800000 in
private theorem centeredIntegral {d : ℕ} {K : Set (Fin d → ℝ)} (hc : IsCompact K) (f : (Fin d → ℝ) → ℝ)
    (cf : ContinuousOn f K) (mass : ∀ r : ℝ,(∫ _x in K,r)=r) (r : ℝ) :
    (∫ x in K,(f x-r)^2) = (∫ x in K,(f x)^2)-2*r*(∫ x in K,f x)+r^2 := by
  have ik (g : (Fin d → ℝ) → ℝ) (hg : ContinuousOn g K) : IntegrableOn g K := hg.integrableOn_compact hc
  have rewr (x : Fin d → ℝ) : (f x-r)^2 = ((f x)^2 - (2*r)*f x) + r^2 := by ring
  simp_rw [rewr]
  rw [integral_add (ik (fun x => (f x)^2-(2*r)*f x) ((cf.pow 2).sub (continuousOn_const.mul cf))) (ik (fun _ => r^2) continuousOn_const),integral_sub (ik (fun x => (f x)^2) (cf.pow 2)) (ik (fun x => (2*r)*f x) (continuousOn_const.mul cf)),integral_const_mul (2*r) f,mass (r^2)]

set_option maxHeartbeats 800000 in
theorem target_bound : KlsIsotropicLipschitzDimExponentBound (1/2) := by
  classical
  intro d K f L hd hL hc _ hvol _ cov lip
  let E := Fin d → ℝ
  let q (x : E) := ∑ j,x j^2
  have cq : Continuous q := by unfold q; fun_prop
  have ik (g : E → ℝ) (hg : ContinuousOn g K) : IntegrableOn g K := hg.integrableOn_compact hc
  have cf : ContinuousOn f K := by
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    let g (y : E) := L * Real.sqrt (∑ j,(y j-x j)^2)
    have cg : Continuous g := by unfold g; fun_prop
    obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp (cg.continuousAt (x:=x)) ε hε
    refine ⟨δ,hδ,fun y hy hxy => ?_⟩
    have hg0 : g x=0 := by simp [g]
    have hg := hh hxy
    rw [hg0,Real.dist_eq,sub_zero,abs_of_nonneg (by dsimp [g]; positivity)] at hg
    exact (lip y hy x hx).trans_lt hg
  have mass (r : ℝ) : (∫ _x in K,r) = r := by
    rw [setIntegral_const]
    change (volume K).toReal*r=r
    rw [hvol,one_mul]
  have trace : (∫ x in K,q x) = (d : ℝ) := by
    unfold q
    rw [integral_finsetSum]
    · simp only [sq]
      simp [cov]
    · intro j _
      exact ik _ (by fun_prop)
  have nonempty : K.Nonempty := by
    by_contra! h
    simp [h] at hvol
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn nonempty cq.continuousOn
  have hqa : q a ≤ d := by
    rw [← mass (q a),← trace]
    exact setIntegral_mono_on (ik _ continuousOn_const) (ik _ cq.continuousOn) hc.measurableSet (fun x hx => hmin hx)
  let mean := ∫ x in K,f x
  have quad := centeredIntegral hc f cf mass
  have shift : (∫ x in K,(f x-mean)^2) ≤ ∫ x in K,(f x-f a)^2 := by
    rw [quad,quad]; nlinarith [sq_nonneg (mean-f a)]
  have amp (x : E) (hx : x ∈ K) : (f x-f a)^2 ≤ L^2*(2*q x+2*q a) := by
    have hs := lip x hx a ha
    have h1 := mul_self_le_mul_self (abs_nonneg _) hs
    rw [← sq,sq_abs,← sq,mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h1
    have h2 := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (show (x j-a j)^2 ≤ 2*(x j)^2+2*(a j)^2 by nlinarith [sq_nonneg (x j+a j)]))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have intbound := setIntegral_mono_on (ik _ ((cf.sub continuousOn_const).pow 2)) (ik _ (continuousOn_const.mul ((continuousOn_const.mul cq.continuousOn).add continuousOn_const))) hc.measurableSet amp
  change (∫ x in K,(f x-f a)^2) ≤ ∫ x in K,L^2*(2*q x+2*q a) at intbound
  rw [integral_const_mul,integral_add (ik (fun x => 2*q x) (continuousOn_const.mul cq.continuousOn)) (ik (fun _ => 2*q a) continuousOn_const),integral_const_mul,trace,mass] at intbound
  change (∫ x in K,(f x-mean)^2) ≤ _
  have hbound := shift.trans intbound
  norm_num
  nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hqa),sq_nonneg L]

end SharpBounds

#print axioms SharpBounds.target_bound
