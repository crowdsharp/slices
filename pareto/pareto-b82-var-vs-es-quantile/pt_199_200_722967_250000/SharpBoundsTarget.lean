/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_b82_var_vs_es_quantile/ -/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Confidence Level α vs. Gaussian VaR vs. Expected Shortfall -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 < y ∧ ∃ z : ℝ, (1 - x) * y ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-z ^ 2 / 2) ∧ (∫ u in Set.Ioi z, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2)) = 1 - x

open MeasureTheory

private noncomputable def gfun (t : ℝ) := Real.exp (-(t^2)/2)

private noncomputable def gnorm : ℝ := Real.sqrt (2 * Real.pi)

private noncomputable def gPoly (N : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range N, (-(t^2)/2)^k / (k.factorial:ℝ)

private theorem expDerivN (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
  simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul n 1

private theorem expTaylor (n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    ∃ c : ℝ,
      Real.exp x - (∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℝ)) =
        Real.exp c * x^(n+1) / ((n+1).factorial:ℝ) := by
  obtain ⟨c,hc,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n:=n) (Ne.symm hx) (Real.contDiff_exp.contDiffOn :
      ContDiffOn ℝ (n+1) Real.exp (Set.uIcc 0 x))
  refine ⟨c, ?_⟩
  have hdiff := uniqueDiffOn_uIcc (Ne.symm hx)
  have hz : (0:ℝ) ∈ Set.uIcc 0 x := Set.left_mem_uIcc
  rw [taylor_within_apply,expDerivN,sub_zero] at he
  conv at he =>
    enter [1,2,2,k]
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff Real.contDiff_exp.contDiffAt hz,
      expDerivN, Real.exp_zero, smul_eq_mul, mul_one,mul_comm,← div_eq_mul_inv]
  exact he

private theorem expPolyBounds (t : ℝ) :
    gPoly 20 t ≤ gfun t ∧ gfun t ≤ gPoly 21 t := by
  by_cases h : t = 0
  · subst t
    simp [gPoly,gfun,Finset.sum_range_succ]
  have hp : 0 < t^2 := sq_pos_of_ne_zero h
  let x : ℝ := -(t^2)/2
  have hx : x < 0 := by dsimp [x]; linarith
  obtain ⟨c,hL⟩ := expTaylor 19 x hx.ne
  obtain ⟨d,hU⟩ := expTaylor 20 x hx.ne
  have hLp : 0 ≤ Real.exp c * x^20 / (20 : ℕ).factorial := by positivity
  have hUp : Real.exp d * x^21 / (21 : ℕ).factorial ≤ 0 := by
    have hpow := (show Odd 21 by decide).pow_nonpos hx.le
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hpow) (by positivity)
  change (∑ k ∈ Finset.range 20, x^k/(k.factorial:ℝ)) ≤ Real.exp x ∧
    Real.exp x ≤ ∑ k ∈ Finset.range 21, x^k/(k.factorial:ℝ)
  exact ⟨by linarith only [hL,hLp],by linarith only [hU,hUp]⟩

private noncomputable def gPrimitive (N : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range N,
    ((-1/2 : ℝ)^k / (k.factorial:ℝ)) * (t^(2*k+1) / ((2*k+1 : ℕ):ℝ))

private theorem gPolyInt (N : ℕ) (t : ℝ) : (∫ x in 0..t, gPoly N x) = gPrimitive N t := by
  have he (k : ℕ) (x : ℝ) :
      (-(x^2)/2)^k / (k.factorial:ℝ) = ((-1/2 : ℝ)^k/(k.factorial:ℝ))*x^(2*k) := by
    rw [show -(x^2)/2 = (-1/2 : ℝ)*x^2 by ring, mul_pow, ← pow_mul]
    ring
  unfold gPoly gPrimitive
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    rfl
  · intro k _
    exact (show Continuous (fun x : ℝ => ((-1/2:ℝ)^k/(k.factorial:ℝ))*x^(2*k)) by fun_prop).intervalIntegrable _ _

private theorem gIntegrable : Integrable gfun := by
  have he : gfun = fun t => Real.exp (-(1/2:ℝ)*t^2) := by
    funext t
    unfold gfun
    congr 1
    ring
  rw [he]
  exact integrable_exp_neg_mul_sq (by norm_num)

private theorem gIntBracket (t : ℝ) (ht : 0 ≤ t) :
    gPrimitive 20 t ≤ (∫ x in 0..t, gfun x) ∧ (∫ x in 0..t, gfun x) ≤ gPrimitive 21 t := by
  have hP (N : ℕ) : IntervalIntegrable (gPoly N) volume 0 t :=
    (show Continuous (gPoly N) by unfold gPoly; fun_prop).intervalIntegrable _ _
  rw [←gPolyInt 20 t, ←gPolyInt 21 t]
  exact ⟨intervalIntegral.integral_mono_on ht (hP 20) gIntegrable.intervalIntegrable
      (fun x _ => (expPolyBounds x).1),
    intervalIntegral.integral_mono_on ht gIntegrable.intervalIntegrable (hP 21)
      (fun x _ => (expPolyBounds x).2)⟩

private theorem normPos : 0 < gnorm := by
  unfold gnorm
  positivity [Real.pi_pos]

private theorem gHalf : (∫ t in Set.Iic (0:ℝ), gfun t) = gnorm/2 := by
  have he : (∫ t in Set.Iic (0:ℝ), gfun t) = ∫ t in Set.Ioi (0:ℝ), gfun (-t) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi (0:ℝ) gfun).symm
  rw [he]
  have hFun : (fun t => gfun (-t)) = fun t => Real.exp (-(1/2:ℝ)*t^2) := by
    funext t
    unfold gfun
    congr 1
    ring
  rw [hFun, integral_gaussian_Ioi]
  unfold gnorm
  congr 2
  ring

private noncomputable def gCDF (t : ℝ) := (1/2:ℝ) + (∫ x in 0..t, gfun x)/gnorm

private theorem gCDF_eq (t : ℝ) (ht : 0 ≤ t) :
    (1/gnorm)*(∫ x in Set.Iic t, gfun x) = gCDF t := by
  have hI : (∫ x in Set.Iic t, gfun x) = gnorm/2 + (∫ x in 0..t, gfun x) := by
    rw [← Set.Iic_union_Ioc_eq_Iic ht,
      setIntegral_union (s := Set.Iic 0) (t := Set.Ioc 0 t) (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc gIntegrable.integrableOn gIntegrable.integrableOn,
      gHalf, intervalIntegral.integral_of_le ht]
  rw [hI]
  unfold gCDF
  field_simp [normPos.ne'] <;> ring

private theorem gCDF_cont : Continuous gCDF := by
  unfold gCDF
  exact continuous_const.add ((gIntegrable.continuous_primitive 0).div_const _)

private theorem normBounds :
    (250662827463100/100000000000000:ℝ) ≤ gnorm ∧
      gnorm ≤ (250662827463101/100000000000000:ℝ) := by
  have hs : gnorm^2 = 2*Real.pi := Real.sq_sqrt (by positivity [Real.pi_pos])
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) normPos.le
    rw [hs]
    linarith only [Real.pi_gt_d20]
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
    rw [hs]
    linarith only [Real.pi_lt_d20]

private theorem gCDFLo : gCDF (128791/50000) ≤ 199/200 := by
  have h := (gIntBracket (128791/50000) (by norm_num)).2
  have he : gPrimitive 21 (128791/50000) ≤
      (99/200:ℝ) * (250662827463100/100000000000000) := by
    norm_num [gPrimitive,Finset.sum_range_succ,Nat.factorial]
  have hs := mul_le_mul_of_nonneg_left normBounds.1 (by norm_num : (0:ℝ) ≤ 99/200)
  have hv := (div_le_iff₀ normPos).2 (h.trans (he.trans hs))
  unfold gCDF
  linarith only [hv]

private theorem gCDFHi : 199/200 ≤ gCDF (32198/12500) := by
  have h := (gIntBracket (32198/12500) (by norm_num)).1
  have he : (99/200:ℝ)*(250662827463101/100000000000000) ≤
      gPrimitive 20 (32198/12500) := by
    norm_num [gPrimitive,Finset.sum_range_succ,Nat.factorial]
  have hs := mul_le_mul_of_nonneg_left normBounds.2 (by norm_num : (0:ℝ) ≤ 99/200)
  have hv := (le_div_iff₀ normPos).2 (hs.trans (he.trans h))
  unfold gCDF
  linarith only [hv]

private theorem gQuant :
    ∃ z : ℝ, z ∈ Set.Icc (128791/50000) (32198/12500) ∧
      gCDF z = 199/200 :=
  intermediate_value_Icc (by norm_num) gCDF_cont.continuousOn ⟨gCDFLo,gCDFHi⟩

private theorem gShortfall (z : ℝ) (hz : z ∈ Set.Icc (128791/50000) (32198/12500)) :
    (2891868/1000000 : ℝ) ≤ 200*(1/gnorm)*gfun z := by
  have hz0 : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 128791/50000).trans hz.1
  have hq := pow_le_pow_left₀ hz0 hz.2 2
  have he : gfun (32198/12500) ≤ gfun z := by
    unfold gfun
    exact Real.exp_le_exp.mpr (by linarith only [hq])
  have hp : (3624419284/100000000000 : ℝ) ≤ gPoly 20 (32198/12500) := by
    norm_num [gPoly,Finset.sum_range_succ,Nat.factorial]
  have hl := hp.trans ((expPolyBounds (32198/12500)).1.trans he)
  have hC := mul_le_mul_of_nonneg_left normBounds.2 (by norm_num : (0:ℝ) ≤ 2891868/1000000)
  have hDiv : (2891868/1000000 : ℝ) ≤ (200*gfun z)/gnorm :=
    (le_div_iff₀ normPos).2 (by linarith only [hl,hC])
  convert hDiv using 1 <;> ring

private theorem gFull : (∫ t, gfun t) = gnorm := by
  have he : gfun = fun t => Real.exp (-(1/2:ℝ)*t^2) := by
    funext t
    unfold gfun
    congr 1
    ring
  rw [he, integral_gaussian]
  unfold gnorm
  congr 1
  ring

theorem target_point : pareto_pred (199/200) (722967/250000) := by
  obtain ⟨z,hz,hq⟩ := gQuant
  have hz0 : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 128791/50000).trans hz.1
  refine ⟨by norm_num, by norm_num, by norm_num, z, ?_, ?_⟩
  · change (1-199/200:ℝ)*(722967/250000:ℝ) ≤ (1/gnorm)*gfun z
    have h := gShortfall z hz
    linarith only [h]
  · change (∫ u in Set.Ioi z, (1/gnorm)*gfun u) = (1-199/200:ℝ)
    rw [integral_const_mul]
    have htotal := integral_add_compl (s:=Set.Ioi z) measurableSet_Ioi gIntegrable
    rw [Set.compl_Ioi,gFull] at htotal
    have h := congrArg (fun a : ℝ => (1/gnorm)*a) htotal
    have hm : (1/gnorm)*gnorm = 1 := by field_simp [normPos.ne']
    rw [mul_add,hm,gCDF_eq z hz0,hq] at h
    linarith only [h]

#print axioms target_point

end CrowdSharp.Pareto
