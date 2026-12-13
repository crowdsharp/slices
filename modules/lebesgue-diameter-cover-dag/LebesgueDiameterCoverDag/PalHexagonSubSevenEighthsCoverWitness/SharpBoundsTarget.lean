import LebesgueDiameterCoverDag.Specs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.Lattice

open scoped Classical

namespace LebesgueDiameterCoverDag.PalHexagonSubSevenEighthsCoverWitness


open MeasureTheory Set
open scoped ENNReal

private noncomputable def height (x : ℝ) : ℝ := 7 / 12 * (1 - |x|)

private def hex : Set (Fin 2 → ℝ) :=
  {z | |z 0| ≤ 1 / 2 ∧ |z 0| + (12 / 7) * |z 1| ≤ 1}

private theorem convex_hex : Convex ℝ hex := by
  intro x hx y hy a b ha hb hab
  have hx' : |x 0| ≤ 1 / 2 ∧ |x 0| + (12 / 7) * |x 1| ≤ 1 := hx
  have hy' : |y 0| ≤ 1 / 2 ∧ |y 0| + (12 / 7) * |y 1| ≤ 1 := hy
  have hAbs (i : Fin 2) : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x i) (b * y i)
  have h₁ := mul_le_mul_of_nonneg_left hx'.1 ha
  have h₂ := mul_le_mul_of_nonneg_left hy'.1 hb
  have h₃ := mul_le_mul_of_nonneg_left hx'.2 ha
  have h₄ := mul_le_mul_of_nonneg_left hy'.2 hb
  exact ⟨by linarith only [hAbs 0, h₁, h₂, hab], by linarith only [hAbs 0, hAbs 1, h₃, h₄, hab]⟩

private theorem volume_hex : volume hex = ENNReal.ofReal (7 / 8 : ℝ) := by
  let D : Set ℝ := Icc (-1 / 2) (1 / 2)
  let B : Set (ℝ × ℝ) := {p | p.1 ∈ D ∧ |p.2| ≤ height p.1}
  have hB : MeasurableSet B :=
    (measurableSet_Icc.preimage continuous_fst.measurable).inter
      (measurableSet_le (continuous_snd.abs.measurable)
        (show Continuous (fun p : ℝ × ℝ => height p.1) by unfold height; fun_prop).measurable)
  have hPre : hex = (@MeasurableEquiv.finTwoArrow ℝ _) ⁻¹' B := by
    ext z
    change (|z 0| ≤ 1 / 2 ∧ |z 0| + (12 / 7) * |z 1| ≤ 1) ↔
      (z 0 ∈ D ∧ |z 1| ≤ height (z 0))
    rw [show z 0 ∈ D ↔ |z 0| ≤ (1 / 2 : ℝ) by
      simpa only [D, mem_Icc, neg_div] using (abs_le (a := z 0) (b := (1 / 2 : ℝ))).symm]
    unfold height
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith only [h₂]⟩
  rw [hPre, (volume_preserving_finTwoArrow ℝ).measure_preimage hB.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hB]
  have hSlice (x : ℝ) : volume ((fun y : ℝ => (x,y)) ⁻¹' B) =
      D.indicator (fun x => ENNReal.ofReal (2 * height x)) x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      have hSet : (fun y : ℝ => (x,y)) ⁻¹' B = Icc (-height x) (height x) := by
        ext y; simp [B, hx, abs_le]
      rw [hSet, Real.volume_Icc]
      ring_nf
    · rw [indicator_of_notMem hx]
      have hSet : (fun y : ℝ => (x,y)) ⁻¹' B = ∅ := by ext y; simp [B, hx]
      simp [hSet]
  simp_rw [hSlice]
  rw [lintegral_indicator measurableSet_Icc]
  have hCont : Continuous (fun x : ℝ => 2 * height x) := by unfold height; fun_prop
  have hInt : IntegrableOn (fun x : ℝ => 2 * height x) D volume :=
    hCont.continuousOn.integrableOn_compact isCompact_Icc
  have hNN : 0 ≤ᵐ[volume.restrict D] (fun x : ℝ => 2 * height x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hh : |x| ≤ (1 / 2 : ℝ) := by
      rw [abs_le]
      simpa only [D, mem_Icc, neg_div] using hx
    dsimp [height]
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN]
  congr 1
  change ∫ x in Icc (-1 / 2 : ℝ) (1 / 2), 2 * height x = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hleft : (∫ x in (-1 / 2 : ℝ)..0, 2 * height x) = 7 / 16 := by
    calc
      _ = ∫ x in (-1 / 2 : ℝ)..0, (7 / 6 : ℝ) + (7 / 6 : ℝ) * x := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x ≤ 0 := (uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0) ▸ hx).2
        dsimp [height]
        rw [abs_of_nonpos hx']
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (by simpa using intervalIntegrable_const)
          ((show Continuous (fun x : ℝ => (7 / 6 : ℝ) * x) by fun_prop).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
        norm_num
  have hright : (∫ x in (0 : ℝ)..(1 / 2), 2 * height x) = 7 / 16 := by
    calc
      _ = ∫ x in (0 : ℝ)..(1 / 2), (7 / 6 : ℝ) - (7 / 6 : ℝ) * x := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : 0 ≤ x := (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hx).1
        dsimp [height]
        rw [abs_of_nonneg hx']
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (by simpa using intervalIntegrable_const)
          ((show Continuous (fun x : ℝ => (7 / 6 : ℝ) * x) by fun_prop).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
        norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (-1/2) 0) (hCont.intervalIntegrable 0 (1/2)), hleft, hright]
  norm_num

private noncomputable def projection (t : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  Real.cos t * z 0 - Real.sin t * z 1

private noncomputable def perpendicular (t : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  Real.sin t * z 0 + Real.cos t * z 1

private theorem projection_width {x y : Fin 2 → ℝ} (h : (x 0 - y 0)^2 + (x 1 - y 1)^2 ≤ 1)
    (t : ℝ) : projection t x - projection t y ≤ 1 := by
  have hrot : (projection t x - projection t y)^2 + (perpendicular t x - perpendicular t y)^2 =
      (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
    unfold projection perpendicular
    linear_combination ((x 0 - y 0)^2 + (x 1 - y 1)^2) * Real.sin_sq_add_cos_sq t
  have hh : (projection t x - projection t y)^2 ≤ 1 := by
    nlinarith only [hrot, h, sq_nonneg (perpendicular t x - perpendicular t y)]
  exact (abs_le.mp ((sq_le_sq₀ (abs_nonneg _) zero_le_one).1 (by simpa [sq_abs] using hh))).2

private noncomputable def center {m : ℕ} (S : Fin (m+1) → Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (fun i => projection t (S i)) -
    Finset.univ.sup' Finset.univ_nonempty (fun i => -projection t (S i))) / 2

private theorem center_continuous {m : ℕ} (S : Fin (m+1) → Fin 2 → ℝ) : Continuous (center S) := by
  unfold center
  have h (i : Fin (m+1)) : Continuous (fun t => projection t (S i)) := by unfold projection; fun_prop
  simpa only [Pi.sub_apply, Finset.sup'_apply, Pi.neg_apply] using
    ((Continuous.finset_sup' Finset.univ_nonempty (fun i _ => h i)).sub
      (Continuous.finset_sup' Finset.univ_nonempty (fun i _ => (h i).neg))).div_const 2

private theorem center_negate {m : ℕ} (S : Fin (m+1) → Fin 2 → ℝ) (t : ℝ) :
    center S (t + Real.pi) = -center S t := by
  unfold center
  simp only [projection, Real.cos_add_pi, Real.sin_add_pi, neg_mul, neg_sub_neg, neg_sub]
  ring

private theorem center_strip {m : ℕ} (S : Fin (m+1) → Fin 2 → ℝ)
    (h : ∀ i j, (S i 0 - S j 0)^2 + (S i 1 - S j 1)^2 ≤ 1)
    (t : ℝ) (i : Fin (m+1)) : |projection t (S i) - center S t| ≤ 1 / 2 := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i => projection t (S i))
  let N := Finset.univ.sup' Finset.univ_nonempty (fun i => -projection t (S i))
  have hM : projection t (S i) ≤ M := Finset.le_sup' (fun j => projection t (S j)) (Finset.mem_univ i)
  have hN : -projection t (S i) ≤ N := Finset.le_sup' (fun j => -projection t (S j)) (Finset.mem_univ i)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => projection t (S i))
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => -projection t (S i))
  have hs : M + N ≤ 1 := by
    change M = _ at ha
    change N = _ at hb
    rw [ha, hb]
    simpa [sub_eq_add_neg] using projection_width (h a b) t
  change |projection t (S i) - (M - N)/2| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hM,hN,hs]

private theorem choose_angle {m : ℕ} (S : Fin (m+1) → Fin 2 → ℝ) :
    ∃ t : ℝ, center S (t + Real.pi / 3) - center S (t + 2 * (Real.pi / 3)) = center S t := by
  let a := Real.pi / 3
  let f : ℝ → ℝ := fun t => center S t - center S (t + a) + center S (t + 2*a)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hf : Continuous f := by
    have := center_continuous S
    exact (this.sub (this.comp (continuous_id.add continuous_const))).add
      (this.comp (continuous_id.add continuous_const))
  have he : f a = -f 0 := by
    dsimp [f]
    rw [show a + 2*a = 0 + Real.pi by dsimp [a]; ring, center_negate]
    have he₁ : center S (0 + a) = center S a := by rw [zero_add]
    have he₂ : center S (0 + 2*a) = center S (a+a) := by rw [zero_add, two_mul]
    rw [he₁, he₂]
    ring
  have hz : 0 ∈ f '' Icc 0 a := by
    by_cases h0 : f 0 ≤ 0
    · exact intermediate_value_Icc ha hf.continuousOn ⟨h0, by linarith⟩
    · exact intermediate_value_Icc' ha hf.continuousOn ⟨by linarith, le_of_not_ge h0⟩
  obtain ⟨t, _, ht⟩ := hz
  exact ⟨t, by dsimp [f, a] at ht; linarith⟩

private theorem projection_shift1 (t : ℝ) (z : Fin 2 → ℝ) :
    projection (t + Real.pi / 3) z =
      projection t z / 2 - (Real.sqrt 3 / 2) * perpendicular t z := by
  unfold projection perpendicular
  rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

private theorem projection_shift2 (t : ℝ) (z : Fin 2 → ℝ) :
    projection (t + 2 * (Real.pi / 3)) z =
      -projection t z / 2 - (Real.sqrt 3 / 2) * perpendicular t z := by
  rw [show t + 2 * (Real.pi / 3) = (t + Real.pi / 3) + Real.pi / 3 by ring, projection_shift1,
    projection_shift1]
  unfold projection perpendicular
  rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  linear_combination
    (Real.cos t * z 0 - Real.sin t * z 1) * (-1/4) * hs

theorem pal_hexagon_sub0875_ok : LebesgueDiameterCoverDag.Specs.PalHexagonSubSevenEighthsCoverWitnessSpec := by
  refine ⟨hex, convex_hex, ?_, ?_, ?_⟩
  · rw [volume_hex, ENNReal.toReal_ofReal (by norm_num)]
  · rw [volume_hex]
    exact ENNReal.ofReal_ne_top
  intro m S hS
  obtain ⟨t, ht⟩ := choose_angle S
  let m₀ := center S t
  let m₁ := center S (t + Real.pi / 3)
  let m₂ := center S (t + 2 * (Real.pi / 3))
  have ht' : m₁ - m₂ = m₀ := ht
  have hrt := Real.sqrt_nonneg (3 : ℝ)
  have hrsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hrtp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt' : (12 / 7 : ℝ) ≤ Real.sqrt 3 := by nlinarith
  refine ⟨t, -m₀, (m₁ + m₂) / Real.sqrt 3, fun i => ?_⟩
  let x := projection t (S i) - m₀
  let y := perpendicular t (S i) + (m₁ + m₂) / Real.sqrt 3
  have h₀ : |x| ≤ 1/2 := center_strip S hS t i
  have hy : Real.sqrt 3 * y = Real.sqrt 3 * perpendicular t (S i) + (m₁ + m₂) := by
    dsimp [y]
    field_simp
  have he₁ : projection (t + Real.pi / 3) (S i) - m₁ = (x - Real.sqrt 3 * y) / 2 := by
    rw [projection_shift1, hy]
    dsimp [x]
    linarith only [ht']
  have he₂ : projection (t + 2 * (Real.pi / 3)) (S i) - m₂ = (-x - Real.sqrt 3 * y) / 2 := by
    rw [projection_shift2, hy]
    dsimp [x]
    linarith only [ht']
  have h₁ := center_strip S hS (t + Real.pi / 3) i
  have h₂ := center_strip S hS (t + 2 * (Real.pi / 3)) i
  change |projection (t + Real.pi / 3) (S i) - m₁| ≤ 1/2 at h₁
  change |projection (t + 2 * (Real.pi / 3)) (S i) - m₂| ≤ 1/2 at h₂
  rw [he₁, abs_le] at h₁
  rw [he₂, abs_le] at h₂
  have hstrip : |x| + Real.sqrt 3 * |y| ≤ 1 := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy' | hy' <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hx, hy'] <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have hfin : |x| + (12 / 7 : ℝ) * |y| ≤ 1 :=
    (add_le_add_right (mul_le_mul_of_nonneg_right hrt' (abs_nonneg y)) |x|).trans hstrip
  change _ ∈ hex
  unfold hex
  simp only [mem_ofPred_eq, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  exact ⟨h₀, hfin⟩

end LebesgueDiameterCoverDag.PalHexagonSubSevenEighthsCoverWitness
