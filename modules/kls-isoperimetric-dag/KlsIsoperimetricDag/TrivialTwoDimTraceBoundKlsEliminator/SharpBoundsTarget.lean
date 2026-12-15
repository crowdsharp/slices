import KlsIsoperimetricDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Order.Compact

open scoped Classical

namespace KlsIsoperimetricDag.TrivialTwoDimTraceBoundKlsEliminator


private def sqdist {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ j : Fin d, (x j - y j)^2

private lemma continuousOn_of_euclidean_bound {d : ℕ} {K : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ L * Real.sqrt (sqdist x y)) :
    ContinuousOn f K := by
  let C : NNReal := ⟨L * Real.sqrt d, by positivity⟩
  apply LipschitzOnWith.continuousOn (K := C)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hcoord (j : Fin d) : (x j-y j)^2 ≤ ‖x-y‖^2 := by
    have hnorm : |x j-y j| ≤ ‖x-y‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x-y) j
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hnorm 2
  have hsum : sqdist x y ≤ (d : ℝ) * ‖x-y‖^2 := by
    calc
      _ ≤ ∑ _j : Fin d, ‖x-y‖^2 := Finset.sum_le_sum (fun j _ => hcoord j)
      _ = _ := by simp [nsmul_eq_mul]
  rw [Real.dist_eq]
  calc
    _ ≤ L * Real.sqrt (sqdist x y) := h x hx y hy
    _ ≤ L * Real.sqrt ((d : ℝ)*‖x-y‖^2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) hL
    _ = (C : ℝ) * dist x y := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
      change L * (Real.sqrt (d : ℝ) * ‖x-y‖) = (L * Real.sqrt (d : ℝ)) * ‖x-y‖
      exact (mul_assoc _ _ _).symm

private lemma integrate_sqdist {d : ℕ} (K : Set (Fin d → ℝ)) (hc : IsCompact K)
    (hvol : (MeasureTheory.volume K).toReal = 1)
    (hcent : ∀ j : Fin d, (∫ x in K, x j) = 0)
    (hdiag : ∀ j : Fin d, (∫ x in K, x j * x j) = 1) (p : Fin d → ℝ) :
    (∫ x in K, sqdist x p) = (d : ℝ) + sqdist p 0 := by
  let μ : MeasureTheory.Measure (Fin d → ℝ) := MeasureTheory.volume.restrict K
  change ∀ j : Fin d, (∫ x, x j ∂μ) = 0 at hcent
  change ∀ j : Fin d, (∫ x, x j * x j ∂μ) = 1 at hdiag
  have hInt (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) :
      MeasureTheory.Integrable g μ :=
    ContinuousOn.integrableOn_compact hc hg.continuousOn
  have hConst (c : ℝ) : (∫ _x, c ∂μ) = c := by
    change (∫ _x in K, c) = c
    rw [MeasureTheory.setIntegral_const]
    change (MeasureTheory.volume K).toReal • c = c
    rw [hvol, one_smul]
  have hcoord (j : Fin d) : (∫ x, (x j - p j)^2 ∂μ) = 1 + (p j)^2 := by
    have hF (x : Fin d → ℝ) : (x j - p j)^2 =
        x j*x j + (-(2*p j)*x j + (p j)^2) := by ring
    simp_rw [hF]
    rw [MeasureTheory.integral_add (hInt _ (by fun_prop)) (hInt _ (by fun_prop)),
      MeasureTheory.integral_add (hInt _ (by fun_prop)) (hInt _ (by fun_prop)),
      MeasureTheory.integral_const_mul, hdiag, hcent, mul_zero, zero_add, hConst]
  change (∫ x, ∑ j : Fin d, (x j - p j)^2 ∂μ) = _
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => hInt _ (by fun_prop))]
  simp only [hcoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sqdist, Pi.zero_apply, sub_zero]

theorem two_d_trace_poincare_ok : KlsIsoperimetricDag.Specs.TrivialTwoDimTraceBoundKlsEliminatorSpec := by

  intro d K f L _hd hL hc _hconv hvol hcent hcov hLip
  let μ : MeasureTheory.Measure (Fin d → ℝ) := MeasureTheory.volume.restrict K
  let Q (x : Fin d → ℝ) := sqdist x 0
  have hQ : Continuous Q := by
    change Continuous (fun x : Fin d → ℝ => ∑ j : Fin d, (x j-(0 : Fin d → ℝ) j)^2)
    fun_prop
  have hne : K.Nonempty := by
    by_contra! he
    simp [he] at hvol
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hne hQ.continuousOn
  have hdiag (j : Fin d) : (∫ x in K, x j * x j) = 1 := by
    simpa using hcov j j
  have hDist (p : Fin d → ℝ) : (∫ x, sqdist x p ∂μ) = (d : ℝ) + Q p :=
    integrate_sqdist K hc hvol hcent hdiag p
  have hConst (c : ℝ) : (∫ _x, c ∂μ) = c := by
    change (∫ _x in K, c) = c
    rw [MeasureTheory.setIntegral_const]
    change (MeasureTheory.volume K).toReal • c = c
    rw [hvol, one_smul]
  have hInt (g : (Fin d → ℝ) → ℝ) (hg : ContinuousOn g K) :
      MeasureTheory.Integrable g μ := ContinuousOn.integrableOn_compact hc hg
  have hQ0 : Q 0 = 0 := by simp [Q,sqdist]
  have hQp : Q p ≤ (d : ℝ) := by
    calc
      _ = (∫ _x, Q p ∂μ) := (hConst _).symm
      _ ≤ (∫ x, Q x ∂μ) := MeasureTheory.setIntegral_mono_on
        (hInt _ continuous_const.continuousOn) (hInt _ hQ.continuousOn) hc.measurableSet hmin
      _ = _ := by simpa only [Q,hQ0,add_zero] using hDist 0
  have hf : ContinuousOn f K := continuousOn_of_euclidean_bound hL hLip
  let m := ∫ x, f x ∂μ
  let c := f p
  have hCenter : (∫ x, f x - m ∂μ) = 0 := by
    rw [MeasureTheory.integral_sub (hInt _ hf) (hInt _ continuous_const.continuousOn),
      hConst]
    exact sub_self m
  have hShift : (∫ x, (f x-c)^2 ∂μ) = (∫ x, (f x-m)^2 ∂μ) + (m-c)^2 := by
    have hh (x) : (f x-c)^2 = (f x-m)^2 + (2*(m-c)*(f x-m) + (m-c)^2) := by ring
    simp_rw [hh]
    have hA : MeasureTheory.Integrable (fun x => (f x-m)^2) μ :=
      hInt _ ((hf.sub continuousOn_const).pow _)
    have hB : MeasureTheory.Integrable (fun x => 2*(m-c)*(f x-m)) μ :=
      hInt _ (continuousOn_const.mul (hf.sub continuousOn_const))
    have hD : MeasureTheory.Integrable (fun _x => (m-c)^2) μ :=
      hInt _ continuous_const.continuousOn
    have hAB := MeasureTheory.integral_add hA (hB.add hD)
    have hBD := MeasureTheory.integral_add hB hD
    simp only [Pi.add_apply] at hAB hBD
    rw [hAB, hBD, MeasureTheory.integral_const_mul, hCenter, mul_zero, zero_add, hConst]
  have hdistCont : Continuous (fun x => sqdist x p) := by
    change Continuous (fun x : Fin d → ℝ => ∑ j : Fin d, (x j - p j)^2)
    fun_prop
  have hPoint (x) (hx : x ∈ K) : (f x-c)^2 ≤ L^2*sqdist x p := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hLip x hx p hp) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hh
    exact hh
  change (∫ x, (f x - m)^2 ∂μ) ≤ _
  calc
    _ ≤ (∫ x, (f x-c)^2 ∂μ) := by rw [hShift]; exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ (∫ x, L^2 * sqdist x p ∂μ) := MeasureTheory.setIntegral_mono_on
      (hInt _ ((hf.sub continuousOn_const).pow _))
      (hInt _ (continuousOn_const.mul hdistCont.continuousOn)) hc.measurableSet hPoint
    _ = L^2 * ((d : ℝ) + Q p) := by rw [MeasureTheory.integral_const_mul,hDist]
    _ ≤ L^2 * (2*(d : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)
    _ = _ := by ring


end KlsIsoperimetricDag.TrivialTwoDimTraceBoundKlsEliminator
