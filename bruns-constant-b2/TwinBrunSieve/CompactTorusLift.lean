import TwinBrunSieve.TorusKernelSamples
import TwinBrunSieve.FareyPareto

/-! Construct the actual conjugated torus kernel from a continuous real-line
function vanishing outside a short interval. Endpoint gluing and all measure
normalizations are proved, including the limiting half-width 1/2. -/
namespace TwinBrunSieve
open MeasureTheory Set
open scoped BigOperators
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem unitTorus_integral_half_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : AddCircle (1 : ℝ) → E) :
    (∫ a, F a ∂AddCircle.haarAddCircle) = ∫ x in (-1/2 : ℝ)..(1/2), F x := by
  have hv : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  rw [← hv,← AddCircle.intervalIntegral_preimage 1 (-1/2) F]
  norm_num

/-- An exact real-line integral conversion; endpoints have measure zero. -/
theorem unitTorus_integral_eq_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : AddCircle (1 : ℝ) → E) (h : ℝ → E)
    (he : ∀ x ∈ Ioo (-1/2 : ℝ) (1/2), F x = h x)
    (hs : ∀ x, (1/2 : ℝ) ≤ |x| → h x = 0) :
    (∫ a, F a ∂AddCircle.haarAddCircle) = ∫ x, h x := by
  rw [unitTorus_integral_half_interval,intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ x in Ioo (-1/2 : ℝ) (1/2), h x :=
      setIntegral_congr_fun measurableSet_Ioo he
    _ = ∫ x, h x := setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro x hx
      apply hs
      by_contra hn
      have hab := abs_lt.mp (lt_of_not_ge hn)
      apply hx
      constructor <;> linarith [hab.1, hab.2])

noncomputable def compactTorusKernel {δ : ℝ} (hδ : δ ≤ 1/2) (h : ℝ → ℂ)
    (hc : Continuous h) (hs : ∀ x, δ ≤ |x| → h x = 0) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨AddCircle.liftIco 1 (-1/2) (fun x => starRingEnd ℂ (h x)), by
    apply AddCircle.liftIco_continuous
    · have hm : h (-1/2) = 0 := hs _ (by
        have he : |(-1/2 : ℝ)| = 1/2 := by rw [abs_of_neg (by norm_num)]; ring
        rw [he]
        exact hδ)
      have hp : h ((-1/2 : ℝ)+1) = 0 := hs _ (by
        have he : |((-1/2 : ℝ)+1)| = 1/2 := by rw [abs_of_pos (by norm_num)]; ring
        rw [he]
        exact hδ)
      simp only [hm,hp]
    · exact (Complex.continuous_conj.comp hc).continuousOn⟩

theorem compactTorusKernel_coe {δ : ℝ} (hδ : δ ≤ 1/2) (h : ℝ → ℂ)
    (hc : Continuous h) (hs : ∀ x, δ ≤ |x| → h x = 0)
    {x : ℝ} (hx : x ∈ Ico (-1/2 : ℝ) (1/2)) :
    compactTorusKernel hδ h hc hs (x : AddCircle (1 : ℝ)) = starRingEnd ℂ (h x) := by
  change AddCircle.liftIco 1 (-1/2) (fun x => starRingEnd ℂ (h x)) (x : AddCircle (1 : ℝ)) = _
  apply AddCircle.liftIco_coe_apply
  convert hx using 1 <;> norm_num

theorem unitTorus_centeredRepresentative_norm (a : AddCircle (1 : ℝ)) :
    ‖a‖ = |((AddCircle.equivIco 1 (-1/2) a : Ico (-1/2 : ℝ) ((-1/2)+1)) : ℝ)| := by
  let x := AddCircle.equivIco 1 (-1/2) a
  have he : ((x.val : ℝ) : AddCircle (1 : ℝ)) = a :=
    (AddCircle.equivIco 1 (-1/2)).symm_apply_apply a
  change ‖a‖ = |x.val|
  calc
    ‖a‖ = ‖(x.val : AddCircle (1 : ℝ))‖ := congrArg norm he.symm
    _ = |x.val| := (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by
      have hx := x.property
      norm_num at hx ⊢
      exact abs_le.mpr ⟨hx.1,hx.2.le⟩)

theorem compactTorusKernel_supported {δ : ℝ} (hδ : δ ≤ 1/2) (h : ℝ → ℂ)
    (hc : Continuous h) (hs : ∀ x, δ ≤ |x| → h x = 0)
    (a : AddCircle (1 : ℝ)) (ha : a ∉ Metric.ball 0 δ) :
    compactTorusKernel hδ h hc hs a = 0 := by
  let x := AddCircle.equivIco 1 (-1/2) a
  have he : ((x.val : ℝ) : AddCircle (1 : ℝ)) = a :=
    (AddCircle.equivIco 1 (-1/2)).symm_apply_apply a
  have hn : ‖a‖ = |x.val| := unitTorus_centeredRepresentative_norm a
  have hxδ : δ ≤ |x.val| := by simpa only [Metric.mem_ball,dist_zero_right,hn,not_lt] using ha
  have hx : x.val ∈ Ico (-1/2 : ℝ) (1/2) :=
    ⟨x.property.1, lt_of_lt_of_eq x.property.2 (by norm_num)⟩
  rw [← he,compactTorusKernel_coe hδ h hc hs hx,hs x.val hxδ]
  simp

/-- No periodization overlap changes the energy, even at width 1/2. -/
theorem compactTorusKernel_energy {δ : ℝ} (hδ : δ ≤ 1/2) (h : ℝ → ℂ)
    (hc : Continuous h) (hs : ∀ x, δ ≤ |x| → h x = 0) :
    (∫ a, ‖compactTorusKernel hδ h hc hs a‖^2 ∂AddCircle.haarAddCircle) =
      ∫ x, ‖h x‖^2 := by
  apply unitTorus_integral_eq_real
  · intro x hx
    rw [compactTorusKernel_coe hδ h hc hs (Ioo_subset_Ico_self hx)]
    simp
  · intro x hx
    rw [hs x (hδ.trans hx)]
    simp

/-- The conjugation in the kernel precisely cancels the inner-product conjugation. -/
theorem compactTorusKernel_pairing {δ : ℝ} (hδ : δ ≤ 1/2) (h : ℝ → ℂ)
    (hc : Continuous h) (hs : ∀ x, δ ≤ |x| → h x = 0)
    (F : AddCircle (1 : ℝ) → ℂ) :
    (∫ a, F a*starRingEnd ℂ (compactTorusKernel hδ h hc hs a) ∂AddCircle.haarAddCircle) =
      ∫ x : ℝ, F x*h x := by
  apply unitTorus_integral_eq_real
  · intro x hx
    rw [compactTorusKernel_coe hδ h hc hs (Ioo_subset_Ico_self hx)]
    simp
  · intro x hx
    rw [hs x (hδ.trans hx)]
    simp

theorem compactTorusKernel_sample {δ : ℝ} (hδ : δ ≤ 1/2) (h : ℝ → ℂ)
    (hc : Continuous h) (hs : ∀ x, δ ≤ |x| → h x = 0) (n : ℤ) :
    torusKernelSample (compactTorusKernel hδ h hc hs) n =
      ∫ x : ℝ, fourier n (x : AddCircle (1 : ℝ))*h x := by
  rw [torusKernelSample_integral]
  exact compactTorusKernel_pairing hδ h hc hs (fourier n)

end TwinBrunSieve
