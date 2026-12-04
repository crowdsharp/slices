import Subcubic.WeightedPrimeBlocks
import Subcubic.WindowSieveApplications

/-! Table 9 weighted prime sums, retaining denominator and endpoint gains. -/
namespace Subcubic
open Oppermann Set
open scoped BigOperators

theorem tableWindow_reciprocal_block (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X a b : ℝ} (hX : (tableWindow i).N ≤ X)
    (ha : (tableWindow i).b₀ ≤ a) (hab : a < b) (hb : b ≤ (tableWindow i).bEnd) :
    (∑ p ∈ primeWindow (X^a) (X^b), logWeight (X^(tableWindow i).bEnd) p/p) ≤
      reciprocalBlockBound X (tableWindow i).k₂ a b := by
  have hw := tableWindow_admissible i
  have hx := window_base_gt_one hw hX
  have hz : 1000 < X^a := lt_of_lt_of_le
    (by linarith [tableWindow_z_uniform i hX] : 1000 < X^(tableWindow i).b₀)
    (Real.rpow_le_rpow_of_exponent_le hx.le ha)
  exact reciprocal_prime_block_bound hgreaves hprime hx hw.k₂_pos
    ((window_boundaries_positive hw).1.trans_le ha) hab hb hz

theorem tableWindow_linear_reciprocal (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X : ℝ} (hX : (tableWindow i).N ≤ X) :
    (∑ p ∈ windowLinearPrimes (tableWindow i) X,
      logWeight (X^(tableWindow i).bEnd) p/p) ≤
      reciprocalBlockBound X (tableWindow i).k₂ (tableWindow i).b₀ (tableWindow i).bSp :=
  tableWindow_reciprocal_block i hgreaves hprime hX le_rfl
    ((tableWindow_admissible i).first_lt_three.trans (tableWindow_admissible i).three_lt_split)
    (tableWindow_admissible i).split_lt_end.le

theorem tableWindow_selberg_shifted_denominator (i : Fin 10)
    {X A p : ℝ} (hX : (tableWindow i).N ≤ X) (hp : 0 < p)
    (hpy : p < X^(tableWindow i).bEnd)
    (hshift : (A-(tableWindow i).τ)*Real.log X ≤ 4*tableSelbergConstant i) :
    Real.log X*(A-logRatio X p)/4 <
      oddSelbergDenominator (Real.sqrt (X^(tableWindow i).τ/p)) := by
  have hx := window_base_gt_one (tableWindow_admissible i) hX
  have he : Real.log X*(A-logRatio X p) = A*Real.log X-Real.log p := by
    dsimp [logRatio]
    field_simp [(Real.log_pos hx).ne']
    <;> ring
  rw [he]
  have h := tableWindow_selberg_denominator_normalized i hX hp hpy
  nlinarith only [h,hshift]

theorem tableWindow_selberg_primary_bound (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X A K : ℝ} (hX : (tableWindow i).N ≤ X) (hK : 0 ≤ K)
    (hA : (tableWindow i).τ ≤ A)
    (hshift : (A-(tableWindow i).τ)*Real.log X ≤ 4*tableSelbergConstant i) :
    (∑ p ∈ windowSelbergPrimes (tableWindow i) X,
      logWeight (X^(tableWindow i).bEnd) p*
        ((K/p)/oddSelbergDenominator (Real.sqrt (X^(tableWindow i).τ/p)))) ≤
      (4*K/Real.log X)*rationalBlockBound X A (tableWindow i).k₂
        (tableWindow i).bSp (tableWindow i).bEnd := by
  let w := tableWindow i
  have hw : WindowAdmissible w := tableWindow_admissible i
  have hx := window_base_gt_one hw hX
  have hx0 : 0 < X := by linarith
  have hL := Real.log_pos hx
  have hz : 1000 < X^w.bSp := lt_of_lt_of_le
    (by linarith [tableWindow_z_uniform i hX] : 1000 < X^w.b₀)
    (Real.rpow_le_rpow_of_exponent_le hx.le (hw.first_lt_three.trans hw.three_lt_split).le)
  have hprimebound := rational_prime_block_bound hgreaves hprime hx hw.k₂_pos
    (window_boundaries_positive hw).2.2.1 hw.split_lt_end le_rfl
    (hw.end_lt_tau.trans_le hA) hz
  have hterms : ∀ p ∈ windowSelbergPrimes w X,
      logWeight (X^w.bEnd) p*((K/p)/oddSelbergDenominator (Real.sqrt (X^w.τ/p))) ≤
      (4*K/Real.log X)*(logWeight (X^w.bEnd) p/((p:ℝ)*(A-logRatio X p))) := by
    intro p hp
    obtain ⟨hpp,hpa,hpy⟩ := mem_primeWindow.mp hp
    have hp0 : (0:ℝ)<p := by exact_mod_cast hpp.pos
    have hb := (logRatio_mem_Icc hx ⟨hpa,hpy.le⟩).2.trans_lt (hw.end_lt_tau.trans_le hA)
    have hlow := tableWindow_selberg_shifted_denominator i hX hp0 hpy hshift
    have hden : 0 < Real.log X*(A-logRatio X p)/4 :=
      div_pos (mul_pos hL (sub_pos.mpr hb)) (by norm_num)
    have hdiv := div_le_div_of_nonneg_left (div_nonneg hK hp0.le) hden hlow.le
    have hwgt : 0 ≤ logWeight (X^w.bEnd) p :=
      logWeight_nonneg (Real.one_lt_rpow hx (window_boundaries_positive hw).2.2.2.1) hp
    have hh := mul_le_mul_of_nonneg_left hdiv hwgt
    convert hh using 1
    field_simp [hL.ne',hp0.ne',(sub_pos.mpr hb).ne']
    <;> ring
  calc
    _ ≤ ∑ p ∈ windowSelbergPrimes w X,
        (4*K/Real.log X)*(logWeight (X^w.bEnd) p/((p:ℝ)*(A-logRatio X p))) :=
      Finset.sum_le_sum hterms
    _ = (4*K/Real.log X)*(∑ p ∈ windowSelbergPrimes w X,
        logWeight (X^w.bEnd) p/((p:ℝ)*(A-logRatio X p))) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hprimebound (by positivity)

theorem tableWindow_selberg_exact_shift (i : Fin 10) {X : ℝ}
    (hX : (tableWindow i).N ≤ X) :
    (tableWindow i).τ ≤ (tableWindow i).τ+4*tableSelbergConstant i/Real.log X ∧
    (((tableWindow i).τ+4*tableSelbergConstant i/Real.log X)-(tableWindow i).τ)*Real.log X ≤
      4*tableSelbergConstant i := by
  have hL := Real.log_pos (window_base_gt_one (tableWindow_admissible i) hX)
  have hc := tableSelbergConstant_positive i
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have he : (((tableWindow i).τ+4*tableSelbergConstant i/Real.log X)-
        (tableWindow i).τ)*Real.log X = 4*tableSelbergConstant i := by
      field_simp [hL.ne']
      <;> ring
    exact he.le

theorem window_regimeII_ratio_bounds {w : SieveWindow} (hw : WindowAdmissible w)
    {X p : ℝ} (hX : w.N ≤ X) (hp : X^w.b₃ ≤ p) (hps : p < X^w.bSp) :
    (199/100:ℝ) < Real.log (X^w.τ/p)/Real.log (X^w.b₀) ∧
    Real.log (X^w.τ/p)/Real.log (X^w.b₀) ≤ 3 := by
  have hx := window_base_gt_one hw hX
  have hp0 := (Real.rpow_pos_of_pos (by linarith : 0<X) w.b₃).trans_le hp
  have hpz : X^w.b₀ ≤ p :=
    (Real.rpow_le_rpow_of_exponent_le hx.le hw.first_lt_three.le).trans hp
  refine ⟨(window_linear_ratio_bounds hw hX hpz hps).1,?_⟩
  have hb := (logRatio_mem_Icc hx ⟨hp,hps.le⟩).1
  rw [window_reduced_log_ratio hw hX hp0]
  have he : (w.τ-w.b₃)*w.k₁ = 3 := by
    dsimp [SieveWindow.b₃]
    field_simp [hw.k₁_pos.ne']
    <;> ring
  dsimp [logRatio] at hb
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) hw.k₁_pos.le]

theorem tableWindow_regimeII_prime_main (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {γ X : ℝ} {F f : ℝ → ℝ} (hform : PublishedExtendedSieveForms γ F f)
    (hX : (tableWindow i).N ≤ X) :
    (∑ p ∈ primeWindow (X^(tableWindow i).b₃) (X^(tableWindow i).bSp),
      logWeight (X^(tableWindow i).bEnd) p*
        F (Real.log (X^(tableWindow i).τ/p)/Real.log (X^(tableWindow i).b₀))/p) ≤
      (2*Real.exp γ/(tableWindow i).k₁)*
        rationalBlockBound X (tableWindow i).τ (tableWindow i).k₂
          (tableWindow i).b₃ (tableWindow i).bSp := by
  let w := tableWindow i
  have hw : WindowAdmissible w := tableWindow_admissible i
  have hx := window_base_gt_one hw hX
  have hz : 1000 < X^w.b₃ := lt_of_lt_of_le
    (by linarith [tableWindow_z_uniform i hX] : 1000 < X^w.b₀)
    (Real.rpow_le_rpow_of_exponent_le hx.le hw.first_lt_three.le)
  have h := mul_le_mul_of_nonneg_left
    (rational_prime_block_bound hgreaves hprime hx hw.k₂_pos
      (window_boundaries_positive hw).2.1 hw.three_lt_split hw.split_lt_end.le hw.end_lt_tau hz)
    (show 0 ≤ 2*Real.exp γ/w.k₁ from
      div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos γ).le) hw.k₁_pos.le)
  rw [Finset.mul_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpp,hpl,hpu⟩ := mem_primeWindow.mp hp
  have hp0 : (0:ℝ)<p := by exact_mod_cast hpp.pos
  have hr := window_regimeII_ratio_bounds hw hX hpl hpu
  rw [hform.upper_initial _ (by linarith [hr.1]) hr.2,
    window_reduced_log_ratio hw hX hp0]
  have hpτ : logRatio X p < w.τ := (logRatio_mem_Icc hx ⟨hpl,hpu.le⟩).2.trans_lt
    (hw.split_lt_end.trans hw.end_lt_tau)
  change logWeight (X^w.bEnd) p*(2*Real.exp γ/((w.τ-logRatio X p)*w.k₁))/p =
    (2*Real.exp γ/w.k₁)*(logWeight (X^w.bEnd) p/((p:ℝ)*(w.τ-logRatio X p)))
  field_simp [hw.k₁_pos.ne',hp0.ne',(sub_pos.mpr hpτ).ne']
  <;> ring

theorem window_regimeII_integral {w : SieveWindow} (hw : WindowAdmissible w) :
    (∫ b in w.b₃..w.bSp, 2*betaKernel w.τ w.k₂ b) =
      2*((Real.log (w.bSp/w.b₃)+(w.τ*w.k₂-1)*
        Real.log ((w.τ-w.bSp)/(w.τ-w.b₃)))/w.τ) := by
  rw [intervalIntegral.integral_const_mul,
    integral_betaKernel (window_boundaries_positive hw).2.1 hw.three_lt_split.le
      (hw.split_lt_end.trans hw.end_lt_tau)]

end Subcubic
