import TwinBrunSieve.TorusLocalBridge
import TwinBrunSieve.DisjointTorusPackets

/-! Translation of continuous torus kernels and their actual L2 realizations. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators ComplexConjugate
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable def torusKernelLp (f : C(AddCircle (1 : ℝ), ℂ)) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f

noncomputable def torusKernelShift (f : C(AddCircle (1 : ℝ), ℂ))
    (a : AddCircle (1 : ℝ)) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨fun x => f (x-a), f.continuous.comp (continuous_id.sub continuous_const)⟩

theorem torusKernelShift_apply (f : C(AddCircle (1 : ℝ), ℂ))
    (a x : AddCircle (1 : ℝ)) : torusKernelShift f a x = f (x-a) := rfl

theorem torus_continuous_integrable {f : AddCircle (1 : ℝ) → ℂ} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem torusKernelLp_norm_sq (f : C(AddCircle (1 : ℝ), ℂ)) :
    ‖torusKernelLp f‖^2 = ∫ x, ‖f x‖^2 ∂AddCircle.haarAddCircle := by
  rw [torus_L2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle f] with x hx
  exact congrArg (fun z : ℂ => ‖z‖^2) hx

theorem torusKernelShift_energy (f : C(AddCircle (1 : ℝ), ℂ))
    (a : AddCircle (1 : ℝ)) : ‖torusKernelLp (torusKernelShift f a)‖^2 = ‖torusKernelLp f‖^2 := by
  simp only [torusKernelLp_norm_sq,torusKernelShift_apply]
  exact integral_sub_right_eq_self (fun x => ‖f x‖^2) a

theorem torusKernelLp_inner (f S : C(AddCircle (1 : ℝ), ℂ)) :
    inner (𝕜 := ℂ) (torusKernelLp f) (torusKernelLp S) =
      ∫ x, S x*starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle :=
  ContinuousMap.inner_toLp AddCircle.haarAddCircle f S

theorem torusKernelShift_pairing (f S : C(AddCircle (1 : ℝ), ℂ))
    (a : AddCircle (1 : ℝ)) :
    inner (𝕜 := ℂ) (torusKernelLp (torusKernelShift f a)) (torusKernelLp S) =
      ∫ x, S (a+x)*starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle := by
  rw [torusKernelLp_inner]
  have h := integral_add_left_eq_self (μ := AddCircle.haarAddCircle)
    (fun x => S x*starRingEnd ℂ (f (x-a))) a
  simpa only [torusKernelShift_apply,add_sub_cancel_left] using h.symm

theorem torusKernelShift_supported (f : C(AddCircle (1 : ℝ), ℂ))
    (a : AddCircle (1 : ℝ)) {δ : ℝ}
    (hf : ∀ x, x ∉ Metric.ball 0 δ → f x = 0) :
    ∀ᵐ x ∂AddCircle.haarAddCircle, x ∉ Metric.ball a δ →
      torusKernelLp (torusKernelShift f a) x = 0 := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
    (torusKernelShift f a)] with x hx
  intro hn
  rw [show torusKernelLp (torusKernelShift f a) x = torusKernelShift f a x from hx,
    torusKernelShift_apply]
  apply hf
  simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hn

theorem torusKernelShift_orthogonal (f g : C(AddCircle (1 : ℝ), ℂ))
    (a b : AddCircle (1 : ℝ)) {δ ε : ℝ}
    (hf : ∀ x, x ∉ Metric.ball 0 δ → f x = 0)
    (hg : ∀ x, x ∉ Metric.ball 0 ε → g x = 0)
    (hab : Disjoint (Metric.ball a δ) (Metric.ball b ε)) :
    inner (𝕜 := ℂ) (torusKernelLp (torusKernelShift f a))
      (torusKernelLp (torusKernelShift g b)) = 0 :=
  L2_inner_zero_of_disjoint_sets _ _ hab (torusKernelShift_supported f a hf)
    (torusKernelShift_supported g b hg)

end TwinBrunSieve
