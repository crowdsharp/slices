import V5MoebiusStrip
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal.V5Transfer.EnvelopeTransfer
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
noncomputable section
def zetaContourLeftSharp (T : ℝ) : ℝ := 1 - zetaZeroFreeWidthSharp T / 4

def zetaContourRectangleSharp (σ T : ℝ) : Set ℂ :=
  Icc (zetaContourLeftSharp T) σ ×ℂ Icc (-T) T

def zetaContourLinearConstantSharp : ℝ :=
  1 + zetaLocalRemainderCoefficientSharp * bMoeb

def zetaContourQuadraticConstantSharp : ℝ :=
  (4000 * zetaContourLinearConstantSharp + 4) * bMoeb / Real.log (6/5) +
    160 * bMoeb

def smoothedMangoldtDecayCoefficientSharp : ℝ :=
  2 * (4000 * zetaContourLinearConstantSharp + zetaContourQuadraticConstantSharp) +
    2 * Real.exp 1 * (1 + zetaContourQuadraticConstantSharp) / Real.pi +
    6 * Real.exp 1 / Real.pi

def smoothedMangoldtDecayBoundSharp (x : ℝ) : ℝ :=
  smoothedMangoldtDecayCoefficientSharp * (Real.log x)^2 *
    Real.exp (-Real.sqrt (Real.log x) / (4000 * zetaContourLinearConstantSharp))

def mangoldtLocalEnvelopeSharp (x : ℝ) : ℝ :=
  smoothedMangoldtDecayCoefficientSharp * (Real.log (2*x))^2 *
    Real.exp (-Real.sqrt (Real.log (x/2)) / (4000 * zetaContourLinearConstantSharp))

def mangoldtExplicitErrorSharp (x : ℝ) : ℝ :=
  5 * Real.sqrt (mangoldtLocalEnvelopeSharp x) + 9 * mangoldtLocalEnvelopeSharp x

def mangoldtLogDecayConstantSharp : ℝ :=
  (1 + Real.log 4)^2 * smoothedMangoldtDecayCoefficientSharp *
    (Nat.factorial 16 : ℝ) * (4000 * zetaContourLinearConstantSharp)^16

def primeThetaLogDecayConstantSharp : ℝ :=
  5 * Real.sqrt mangoldtLogDecayConstantSharp + 9 * mangoldtLogDecayConstantSharp + 1280

theorem zetaContourLinearConstantSharp_ge_one : 1 ≤ zetaContourLinearConstantSharp := by
  have := mul_nonneg zetaLocalRemainderCoefficientSharp_pos.le bMoeb_pos.le
  unfold zetaContourLinearConstantSharp
  linarith

theorem zetaContourQuadraticConstantSharp_pos : 0 < zetaContourQuadraticConstantSharp := by
  have := zetaContourLinearConstantSharp_ge_one
  have := bMoeb_pos
  have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold zetaContourQuadraticConstantSharp
  positivity

theorem smoothedMangoldtDecayCoefficientSharp_pos : 0 < smoothedMangoldtDecayCoefficientSharp := by
  have := zetaContourLinearConstantSharp_ge_one
  have := zetaContourQuadraticConstantSharp_pos
  unfold smoothedMangoldtDecayCoefficientSharp
  positivity

theorem mangoldtLogDecayConstantSharp_pos : 0 < mangoldtLogDecayConstantSharp := by
  have := smoothedMangoldtDecayCoefficientSharp_pos
  have := zetaContourLinearConstantSharp_ge_one
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold mangoldtLogDecayConstantSharp
  positivity

theorem primeThetaLogDecayConstantSharp_pos : 0 < primeThetaLogDecayConstantSharp := by
  have := mangoldtLogDecayConstantSharp_pos
  unfold primeThetaLogDecayConstantSharp
  positivity

theorem zetaZeroFreeWidthSharp_antitone_abs {u t : ℝ} (hut : |u| ≤ |t|) :
    zetaZeroFreeWidthSharp t ≤ zetaZeroFreeWidthSharp u := by
  unfold zetaZeroFreeWidthSharp
  exact div_le_div_of_nonneg_left (by norm_num)
    (by have := zetaLocalErrorBudgetSharp_ge_one u; linarith)
    (mul_le_mul_of_nonneg_left (zetaLocalErrorBudgetSharp_mono_abs hut) (by norm_num))

theorem zetaContourLeftSharp_half_lt_one (T : ℝ) :
    1/2 ≤ zetaContourLeftSharp T ∧ zetaContourLeftSharp T < 1 := by
  have hle := zetaZeroFreeWidthSharp_le T
  have hpos := zetaZeroFreeWidthSharp_pos T
  unfold zetaContourLeftSharp
  exact ⟨by linarith, by linarith⟩

theorem zetaContourBoundSharp_nonneg (t : ℝ) : 0 ≤ zetaContourBoundSharp t := by
  have hA := zetaLocalErrorBudgetSharp_ge_one t
  have hL : 0 ≤ moebiusEnvelope (t) := (moebiusEnvelope_pos t).le
  have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold zetaContourBoundSharp
  positivity

theorem zetaContourBoundSharp_mono_abs {u t : ℝ} (h : |u| ≤ |t|) :
    zetaContourBoundSharp u ≤ zetaContourBoundSharp t := by
  have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  have hLu : 0 ≤ moebiusEnvelope (u) := (moebiusEnvelope_pos u).le
  have hL : moebiusEnvelope (u) ≤ moebiusEnvelope (t) := moebiusEnvelope_mono_abs h
  have hA := zetaLocalErrorBudgetSharp_mono_abs h
  unfold zetaContourBoundSharp
  exact add_le_add (mul_le_mul (by linarith) (div_le_div_of_nonneg_right hL hd.le)
    (div_nonneg hLu hd.le) (by have := zetaLocalErrorBudgetSharp_ge_one t; linarith))
    (mul_le_mul_of_nonneg_left hL (by norm_num))

/-- Parametric rectangle shift on any zero-free abscissa a in [1/2, 1). -/
theorem smoothedMangoldtSum_parametric_shift {x a σ T : ℝ}
    (hx : 0 < x) (ha_half : 1/2 ≤ a) (ha1 : a < 1) (hσ : 1 < σ) (hT : 0 < T)
    (hnon : ∀ s ∈ Icc a σ ×ℂ Icc (-T) T, zetaPoleRemoved s ≠ 0) :
    ‖(smoothedMangoldtSum x : ℂ) - (x : ℂ)/2‖ ≤
      ‖zetaSmoothedPerronTruncated a x T‖ +
      ‖Complex.I / (2*(Real.pi:ℂ)) *
        ((∫ r in a..σ, zetaPerronFunction x (perronVertical r (-T))) -
          ∫ r in a..σ, zetaPerronFunction x (perronVertical r T))‖ +
      (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) := by
  have hab : a ≤ σ := ha1.le.trans hσ.le
  have hTT : -T ≤ T := by linarith
  have hpos_re : ∀ s ∈ Icc a σ ×ℂ Icc (-T) T, 0 < s.re :=
    fun s hs => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (ha_half.trans hs.1.1)
  have hd_rect : DifferentiableOn ℂ (zetaPerronPoleRemoved x) ([[a, σ]] ×ℂ [[-T, T]]) := by
    rw [uIcc_of_le hab, uIcc_of_le hTT]
    intro s hs
    exact (zetaPerronPoleRemoved_differentiableAt x (hpos_re s hs) (hnon s hs)).differentiableWithinAt
  have hrect0 : perronRectangleBoundary (zetaPerronPoleRemoved x) a σ T = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (zetaPerronPoleRemoved x) (perronVertical a (-T)) (perronVertical σ T)
      (by simpa only [perronVertical_re, perronVertical_im] using hd_rect)
    simp only [perronVertical_re, perronVertical_im, smul_eq_mul] at h
    simpa only [perronRectangleBoundary, perronVertical] using h
  have hmem (r t : ℝ) (hr : r ∈ Icc a σ) (ht : t ∈ Icc (-T) T) :
      perronVertical r t ∈ Icc a σ ×ℂ Icc (-T) T :=
    ⟨by simpa only [Set.mem_preimage, perronVertical_re] using hr,
      by simpa only [Set.mem_preimage, perronVertical_im] using ht⟩
  have hcorr : perronRectangleBoundary
      (fun s => zetaPerronFunction x s - ((x:ℂ)/2)/(s-1)) a σ T = 0 := by
    have he : ∀ s ∈ Icc a σ ×ℂ Icc (-T) T, s ≠ 1 →
        zetaPerronFunction x s - ((x:ℂ)/2)/(s-1) = zetaPerronPoleRemoved x s := by
      intro s hs hn
      rw [zetaPerronFunction_pole_decomposition hx hn (hnon s hs)]
      ring
    have hhor : ∀ t ∈ ({-T, T} : Set ℝ),
        (∫ r in a..σ, zetaPerronFunction x (perronVertical r t) - ((x:ℂ)/2)/(perronVertical r t - 1)) =
        ∫ r in a..σ, zetaPerronPoleRemoved x (perronVertical r t) := by
      intro t hmt
      have htt : t ∈ Icc (-T) T := by rcases hmt with h|h <;> simp_all [Set.mem_singleton_iff]
      have htn : t ≠ 0 := by rcases hmt with h|h <;> simp_all [Set.mem_singleton_iff, hT.ne']
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hab] at hr
      apply he _ (hmem r t hr htt)
      intro h; exact htn (by simpa using congrArg Complex.im h)
    have hver : ∀ r ∈ ({a, σ} : Set ℝ),
        (∫ t in -T..T, zetaPerronFunction x (perronVertical r t) - ((x:ℂ)/2)/(perronVertical r t - 1)) =
        ∫ t in -T..T, zetaPerronPoleRemoved x (perronVertical r t) := by
      intro r hmr
      have hrr : r ∈ Icc a σ := by rcases hmr with h|h <;> simp_all [Set.mem_singleton_iff]
      have hrn : r ≠ 1 := by
        rcases hmr with h|h
        · exact h ▸ ha1.ne
        · exact (Set.mem_singleton_iff.mp h) ▸ hσ.ne'
      apply intervalIntegral.integral_congr
      intro t htm
      rw [uIcc_of_le hTT] at htm
      apply he _ (hmem r t hrr htm)
      intro h; exact hrn (by simpa using congrArg Complex.re h)
    unfold perronRectangleBoundary
    rw [hhor (-T) (by simp), hhor T (by simp), hver σ (by simp), hver a (by simp)]
    exact hrect0
  have hf_int : PerronRectangleIntegrable (zetaPerronFunction x) a σ T := by
    have hhor_i (t : ℝ) (ht : t = -T ∨ t = T) :
        IntervalIntegrable (fun r => zetaPerronFunction x (perronVertical r t)) volume a σ := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      apply continuousOn_of_forall_continuousAt
      intro r hr
      have htt : t ∈ Icc (-T) T := by rcases ht with rfl|rfl <;> exact ⟨by linarith, by linarith⟩
      have hne : perronVertical r t ≠ 1 := by
        intro he; have hi : t = 0 := by simpa using congrArg Complex.im he
        rcases ht with h|h <;> linarith
      have hc : Continuous (fun u : ℝ => perronVertical u t) :=
        Complex.continuous_ofReal.add continuous_const
      exact (zetaPerronFunction_continuousAt hx (hpos_re _ (hmem r t hr htt)) hne
        (hnon _ (hmem r t hr htt))).comp (f := fun u : ℝ => perronVertical u t) hc.continuousAt
    have hver_i (r : ℝ) (hr : r = a ∨ r = σ) :
        IntervalIntegrable (fun t => zetaPerronFunction x (perronVertical r t)) volume (-T) T := by
      apply ContinuousOn.intervalIntegrable_of_Icc hTT
      apply continuousOn_of_forall_continuousAt
      intro t ht
      have hrr : r ∈ Icc a σ := by rcases hr with rfl|rfl <;> exact ⟨by linarith, by linarith⟩
      have hne : perronVertical r t ≠ 1 := by
        intro he; have hi : r = 1 := by simpa using congrArg Complex.re he
        rcases hr with h|h <;> linarith
      exact (zetaPerronFunction_continuousAt hx (hpos_re _ (hmem r t hrr ht)) hne
        (hnon _ (hmem r t hrr ht))).comp (perronVertical_continuous r).continuousAt
    exact ⟨hhor_i _ (.inl rfl), hhor_i _ (.inr rfl), hver_i _ (.inr rfl), hver_i _ (.inl rfl)⟩
  have hp_int : PerronRectangleIntegrable (fun s => ((x:ℂ)/2)/(s-1)) a σ T := by
    simpa only [mul_one_div] using (rectanglePole_integrable ha1 hσ hT).const_mul ((x:ℂ)/2)
  rw [perronRectangleBoundary_sub hf_int hp_int, sub_eq_zero] at hcorr
  have hpole_val : perronRectangleBoundary (fun s => ((x:ℂ)/2)/(s-1)) a σ T =
      2*(Real.pi:ℂ)*Complex.I*((x:ℂ)/2) := by
    rw [show (fun s : ℂ => ((x:ℂ)/2)/(s-1)) = (fun s => ((x:ℂ)/2)*(1/(s-1))) by funext s<;> ring,
      perronRectangleBoundary_const_mul, rectanglePole_boundary_integral ha1 hσ hT]
    ring
  rw [hpole_val] at hcorr
  have hvshift : (∫ t in -T..T, zetaPerronFunction x (perronVertical σ t)) =
      (∫ t in -T..T, zetaPerronFunction x (perronVertical a t)) +
        2*(Real.pi:ℂ)*((x:ℂ)/2) +
        Complex.I*((∫ r in a..σ, zetaPerronFunction x (perronVertical r (-T))) -
          ∫ r in a..σ, zetaPerronFunction x (perronVertical r T)) := by
    unfold perronRectangleBoundary at hcorr
    apply mul_left_cancel₀ Complex.I_ne_zero
    simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    linear_combination hcorr
  let H : ℂ := Complex.I / (2*(Real.pi:ℂ)) *
    ((∫ r in a..σ, zetaPerronFunction x (perronVertical r (-T))) -
      ∫ r in a..σ, zetaPerronFunction x (perronVertical r T))
  have htrunc_shift : zetaSmoothedPerronTruncated σ x T =
      (x:ℂ)/2 + zetaSmoothedPerronTruncated a x T + H := by
    unfold zetaSmoothedPerronTruncated
    simp_rw [← zetaPerronFunction_vertical]
    rw [hvshift]
    dsimp [H]
    have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have happ := smoothedMangoldtSum_perron_approximation hσ hx hT
  rw [htrunc_shift] at happ
  let Sx : ℂ := (smoothedMangoldtSum x : ℂ)
  let L : ℂ := zetaSmoothedPerronTruncated a x T
  have he : Sx - (x:ℂ)/2 = (Sx - ((x:ℂ)/2 + L + H)) + (L + H) := by ring
  rw [he]
  have h1 := norm_add_le (Sx - ((x:ℂ)/2 + L + H)) (L + H)
  have h2 := norm_add_le L H
  change ‖Sx - ((x:ℂ)/2 + L + H)‖ ≤ _ at happ
  linarith


end
end JacobsthalFormal.V5Transfer.EnvelopeTransfer
