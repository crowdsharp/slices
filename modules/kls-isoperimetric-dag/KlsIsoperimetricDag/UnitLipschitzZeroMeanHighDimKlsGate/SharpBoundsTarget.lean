import KlsIsoperimetricDag.Specs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace KlsIsoperimetricDag.UnitLipschitzZeroMeanHighDimKlsGate


theorem unit_lip_zeromean_kls_gate_ok : KlsIsoperimetricDag.Specs.UnitLipschitzZeroMeanHighDimKlsGateSpec := by

  intro zero traceBound ⟨C, hC, unit⟩
  refine ⟨max C 2, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro d K f L hd hL hc hconv hvol hcent hcov hLip
  by_cases hzero : L = 0
  · subst L
    have h0 := zero d K f hd hc hvol (by simpa using hLip)
    simp [h0]
  by_cases hd1 : d = 1
  · subst d
    have ht := traceBound 1 K f L hd hL hc hconv hvol hcent hcov hLip
    simp only [Nat.cast_one, mul_one] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right C (2:ℝ)) (sq_nonneg L))
  let m := ∫ y in K, f y
  let g (x : Fin d → ℝ) := L⁻¹ * (f x - m)
  have hmean : (∫ y in K, f y - m) = 0 := by
    let μ : MeasureTheory.Measure (Fin d → ℝ) := MeasureTheory.volume.restrict K
    have _finite : MeasureTheory.IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_restrict.mpr (by
      intro htop
      rw [htop, ENNReal.toReal_top] at hvol
      exact zero_ne_one hvol)
    by_cases hf : MeasureTheory.Integrable f μ
    · rw [MeasureTheory.integral_sub hf (MeasureTheory.integrable_const m),
        MeasureTheory.setIntegral_const]
      change m - (MeasureTheory.volume K).toReal • m = 0
      rw [hvol, one_smul, sub_self]
    · have hf0 : (∫ y in K, f y) = 0 := MeasureTheory.integral_undef hf
      have hm0 : m = 0 := hf0
      simpa only [hm0, sub_zero] using hf0
  have hgmean : (∫ y in K, g y) = 0 := by
    change (∫ y in K, L⁻¹ * (f y - m)) = 0
    rw [MeasureTheory.integral_const_mul, hmean, mul_zero]
  have hgLip (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      |g x - g y| ≤ Real.sqrt (∑ j : Fin d, (x j - y j)^2) := by
    have hdiff : g x - g y = L⁻¹ * (f x - f y) := by dsimp [g]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hL)]
    calc
      _ ≤ L⁻¹ * (L * Real.sqrt (∑ j : Fin d, (x j - y j)^2)) :=
        mul_le_mul_of_nonneg_left (hLip x hx y hy) (inv_nonneg.mpr hL)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hzero, one_mul]
  have hg2 := unit d K g (by omega) hc hconv hvol hcent hcov hgmean hgLip
  have hscale (x : Fin d → ℝ) : (f x - m)^2 = L^2 * (g x)^2 := by
    have hx : L * g x = f x - m := by
      dsimp only [g]
      rw [← mul_assoc, mul_inv_cancel₀ hzero, one_mul]
    rw [← hx, mul_pow]
  change (∫ x in K, (f x - m)^2) ≤ _
  simp only [hscale, MeasureTheory.integral_const_mul]
  calc
    _ ≤ L^2 * C := mul_le_mul_of_nonneg_left hg2 (sq_nonneg L)
    _ ≤ _ := by rw [mul_comm (max C 2)]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg L)


end KlsIsoperimetricDag.UnitLipschitzZeroMeanHighDimKlsGate
