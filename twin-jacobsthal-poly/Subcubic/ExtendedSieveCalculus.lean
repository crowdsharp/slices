import Subcubic.RiemannBounds

/-! The elementary integral defining the extended linear-sieve function.
These are definitions and proved calculus facts, not assumptions about a
published sieve theorem. -/
namespace Subcubic
open Set MeasureTheory
open scoped BigOperators

noncomputable def sieveIntegrand (t : ℝ) : ℝ := Real.log (t-1)/t
noncomputable def sieveNumerator (u : ℝ) : ℝ :=
  1+∫ t in (2:ℝ)..(u-1), sieveIntegrand t
noncomputable def extendedSieveF (u : ℝ) : ℝ := sieveNumerator u/u
noncomputable def sieveDerivativeNumerator (u : ℝ) : ℝ :=
  u*Real.log (u-2)/(u-1)-sieveNumerator u

theorem log_three_lt_eleven_tenths : Real.log 3 < (11/10:ℝ) := by
  have h : (1:ℝ) < Real.log 3 ∧ Real.log 3 < 11/10 := by
    apply Oppermann.log_bounds_from_series 24 <;>
      norm_num [Finset.sum_range_succ] <;>
      (rw [abs_of_pos (by norm_num)] <;> norm_num)
  exact h.2

theorem sieveIntegrand_hasDerivAt {t : ℝ} (ht : 1 < t) :
    HasDerivAt sieveIntegrand
      ((t-(t-1)*Real.log (t-1))/(t^2*(t-1))) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t-1 ≠ 0 := by linarith
  convert (((hasDerivAt_id t).sub_const 1).log ht1).div (hasDerivAt_id t) ht0 using 1 <;>
    dsimp [sieveIntegrand]
  field_simp [ht0, ht1]
  <;> ring
  <;> simp

theorem sieveIntegrand_continuousAt {t : ℝ} (ht : 1 < t) :
    ContinuousAt sieveIntegrand t := (sieveIntegrand_hasDerivAt ht).continuousAt

theorem sieveIntegrand_strictMono : StrictMonoOn sieveIntegrand (Icc 2 4) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (sieveIntegrand_continuousAt (by linarith [ht.1])).continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  have htl := ht.1
  have hth := ht.2
  rw [(sieveIntegrand_hasDerivAt (by linarith [ht.1])).deriv]
  have hl := (Real.log_le_log (by linarith : 0<t-1) (show t-1≤3 by linarith [ht.2])).trans_lt
    log_three_lt_eleven_tenths
  apply div_pos
  · nlinarith [mul_pos (show 0<t-1 by linarith [ht.1]) (sub_pos.mpr hl)]
  · exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith)

theorem sieveIntegrand_nonneg {t : ℝ} (ht : 2 ≤ t) : 0 ≤ sieveIntegrand t := by
  exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)

theorem sieveNumerator_hasDerivAt {u : ℝ} (hu : 3 ≤ u) :
    HasDerivAt sieveNumerator (sieveIntegrand (u-1)) u := by
  have hcont : ContinuousOn sieveIntegrand (Icc 2 (u-1)) :=
    fun t ht => (sieveIntegrand_continuousAt (by linarith [ht.1])).continuousWithinAt
  have hi : IntervalIntegrable sieveIntegrand volume 2 (u-1) :=
    hcont.intervalIntegrable_of_Icc (by linarith)
  have hc := sieveIntegrand_continuousAt (show 1<u-1 by linarith)
  have hm : StronglyMeasurable sieveIntegrand :=
    ((Real.measurable_log.comp (measurable_id.sub_const 1)).div measurable_id).stronglyMeasurable
  have hd := (intervalIntegral.integral_hasDerivAt_right hi
    hm.stronglyMeasurableAtFilter hc).comp u ((hasDerivAt_id u).sub_const 1)
  unfold sieveNumerator
  simpa only [Function.comp_apply, id_eq, mul_one] using hd.const_add (1 : ℝ)

theorem sieveNumerator_one_le {u : ℝ} (hu : 3 ≤ u) : 1 ≤ sieveNumerator u := by
  have h := intervalIntegral.integral_nonneg (f := sieveIntegrand) (μ := volume) (show 2≤u-1 by linarith)
    (fun t ht => sieveIntegrand_nonneg ht.1)
  dsimp [sieveNumerator]
  linarith

theorem sieveNumerator_strictMono : StrictMonoOn sieveNumerator (Icc 3 5) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun u hu => (sieveNumerator_hasDerivAt hu.1).continuousAt.continuousWithinAt)
  intro u hu
  rw [interior_Icc] at hu
  have hul := hu.1
  have huh := hu.2
  rw [(sieveNumerator_hasDerivAt hu.1.le).deriv]
  dsimp [sieveIntegrand]
  apply div_pos
  · apply Real.log_pos; linarith [hu.1]
  · linarith [hu.1]

theorem extendedSieveF_hasDerivAt {u : ℝ} (hu : 3 ≤ u) :
    HasDerivAt extendedSieveF (sieveDerivativeNumerator u/u^2) u := by
  have hu0 : u ≠ 0 := by linarith
  convert (sieveNumerator_hasDerivAt hu).div (hasDerivAt_id u) hu0 using 1 <;>
    dsimp [extendedSieveF, sieveDerivativeNumerator, sieveIntegrand]
  congr 1
  rw [show u-1-1=u-2 by ring]
  ring

theorem sieveDerivativeNumerator_hasDerivAt {u : ℝ} (hu : 3 ≤ u) :
    HasDerivAt sieveDerivativeNumerator
      (u/(u-1)^2*((u-1)/(u-2)-Real.log (u-2))) u := by
  have h1 : u-1 ≠ 0 := by linarith
  have h2 : u-2 ≠ 0 := by linarith
  have hd := (((hasDerivAt_id u).mul (((hasDerivAt_id u).sub_const 2).log h2)).div
    ((hasDerivAt_id u).sub_const 1) h1).sub (sieveNumerator_hasDerivAt hu)
  convert hd using 1 <;> dsimp [sieveDerivativeNumerator, sieveIntegrand]
  rw [show u-1-1=u-2 by ring]
  field_simp
  <;> ring

theorem sieveDerivativeNumerator_strictMono :
    StrictMonoOn sieveDerivativeNumerator (Icc 3 5) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun u hu => (sieveDerivativeNumerator_hasDerivAt hu.1).continuousAt.continuousWithinAt)
  intro u hu
  rw [interior_Icc] at hu
  have hul := hu.1
  have huh := hu.2
  rw [(sieveDerivativeNumerator_hasDerivAt hu.1.le).deriv]
  have hlog := (Real.log_le_log (by linarith : 0<u-2)
    (show u-2≤3 by linarith [hu.2])).trans_lt log_three_lt_eleven_tenths
  have hr : (4/3:ℝ) ≤ (u-1)/(u-2) := by
    apply (le_div_iff₀ (by linarith : 0<u-2)).mpr
    linarith [hu.2]
  exact mul_pos (div_pos (by linarith [hu.1]) (sq_pos_of_pos (by linarith [hu.1])))
    (by linarith)

end Subcubic
