import JacobsthalFormal.RectanglePoleIntegralV224

/-! Integrability on all four sides and justified linearity of rectangular
boundary integrals, instantiated for the actual zeta Perron integrand. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

structure PerronRectangleIntegrable (f : ℂ → ℂ) (a b T : ℝ) : Prop where
  bottom : IntervalIntegrable (fun r => f (perronVertical r (-T))) volume a b
  top : IntervalIntegrable (fun r => f (perronVertical r T)) volume a b
  right : IntervalIntegrable (fun t => f (perronVertical b t)) volume (-T) T
  left : IntervalIntegrable (fun t => f (perronVertical a t)) volume (-T) T

theorem perronRectangleBoundary_sub {f g : ℂ → ℂ} {a b T : ℝ}
    (hf : PerronRectangleIntegrable f a b T) (hg : PerronRectangleIntegrable g a b T) :
    perronRectangleBoundary (fun s => f s-g s) a b T =
      perronRectangleBoundary f a b T - perronRectangleBoundary g a b T := by
  unfold perronRectangleBoundary
  rw [intervalIntegral.integral_sub hf.bottom hg.bottom,
    intervalIntegral.integral_sub hf.top hg.top,
    intervalIntegral.integral_sub hf.right hg.right,
    intervalIntegral.integral_sub hf.left hg.left]
  ring

theorem perronRectangleBoundary_const_mul (c : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    perronRectangleBoundary (fun s => c*f s) a b T = c*perronRectangleBoundary f a b T := by
  simp only [perronRectangleBoundary, intervalIntegral.integral_const_mul]
  ring

theorem PerronRectangleIntegrable.const_mul {f : ℂ → ℂ} {a b T : ℝ}
    (hf : PerronRectangleIntegrable f a b T) (c : ℂ) :
    PerronRectangleIntegrable (fun s => c*f s) a b T :=
  ⟨hf.bottom.const_mul c, hf.top.const_mul c, hf.right.const_mul c, hf.left.const_mul c⟩

private theorem rectangleIntegrable_of_continuousAt {f : ℂ → ℂ} {a b T : ℝ}
    (ha : a < 1) (hb : 1 < b) (hT : 0 < T)
    (hf : ∀ s ∈ Icc a b ×ℂ Icc (-T) T, s ≠ 1 → ContinuousAt f s) :
    PerronRectangleIntegrable f a b T := by
  have hab : a ≤ b := ha.le.trans hb.le
  have hTT : -T ≤ T := by linarith
  have hp (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc (-T) T) :
      perronVertical r t ∈ Icc a b ×ℂ Icc (-T) T := by
    constructor
    · change (perronVertical r t).re ∈ Icc a b
      simpa using hr
    · change (perronVertical r t).im ∈ Icc (-T) T
      simpa using ht
  have hhor (t : ℝ) (ht : t = -T ∨ t = T) :
      IntervalIntegrable (fun r => f (perronVertical r t)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply continuousOn_of_forall_continuousAt
    intro r hr
    have htt : t ∈ Icc (-T) T := by rcases ht with rfl|rfl <;> exact ⟨by linarith, by linarith⟩
    have hne : perronVertical r t ≠ 1 := by
      intro he
      have hi : t = 0 := by simpa using congrArg Complex.im he
      rcases ht with h|h <;> linarith
    have hc : Continuous (fun u : ℝ => perronVertical u t) :=
      Complex.continuous_ofReal.add continuous_const
    exact (hf _ (hp r t hr htt) hne).comp (f := fun u : ℝ => perronVertical u t) hc.continuousAt
  have hver (r : ℝ) (hr : r = a ∨ r = b) :
      IntervalIntegrable (fun t => f (perronVertical r t)) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hTT
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have hrr : r ∈ Icc a b := by rcases hr with rfl|rfl <;> exact ⟨by linarith, by linarith⟩
    have hne : perronVertical r t ≠ 1 := by
      intro he
      have hi : r = 1 := by simpa using congrArg Complex.re he
      rcases hr with h|h <;> linarith
    exact (hf _ (hp r t hrr ht) hne).comp (perronVertical_continuous r).continuousAt
  exact ⟨hhor _ (Or.inl rfl), hhor _ (Or.inr rfl), hver _ (Or.inr rfl), hver _ (Or.inl rfl)⟩

theorem rectanglePole_integrable {a b T : ℝ} (ha : a < 1) (hb : 1 < b) (hT : 0 < T) :
    PerronRectangleIntegrable (fun s => 1/(s-1)) a b T := by
  apply rectangleIntegrable_of_continuousAt ha hb hT
  intro s _ hs
  have hnum : ContinuousAt (fun _ : ℂ => (1 : ℂ)) s := continuousAt_const
  have hden : ContinuousAt (fun z : ℂ => z - 1) s := continuousAt_id.sub continuousAt_const
  exact hnum.div hden (sub_ne_zero.mpr hs)

theorem zetaPerronFunction_continuousAt {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs : 0 < s.re) (hne : s ≠ 1) (hG : zetaPoleRemoved s ≠ 0) :
    ContinuousAt (zetaPerronFunction x) s := by
  have hc : ContinuousAt (fun z => ((x : ℂ)/2)/(z-1)+zetaPerronPoleRemoved x z) s :=
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hne)).add
      (zetaPerronPoleRemoved_differentiableAt x hs hG).continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hne,
    (zetaPoleRemoved_differentiable.continuous.continuousAt).eventually_ne hG] with z hz hzg
  exact zetaPerronFunction_pole_decomposition hx hz hzg

/-- Integrability of the actual function on each side is proved from the zero-free rectangle. -/
theorem zetaPerronFunction_rectangleIntegrable {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    PerronRectangleIntegrable (zetaPerronFunction x) (zetaContourLeft T) σ T := by
  apply rectangleIntegrable_of_continuousAt (zetaContourLeft_lt_one T) hσ hT
  intro s hs hne
  exact zetaPerronFunction_continuousAt hx (zetaContourRectangle_re_pos hs) hne
    (zetaPoleRemoved_ne_zero_on_contour_rectangle hs)

end
end JacobsthalFormal
