import Subcubic.SieveNumeratorPolynomials
import Subcubic.WindowCutoffs
import Oppermann.WeightedIntegral

/-! The nonlinear first-regime integral and its upward polynomial sums. -/
namespace Subcubic
open Oppermann Set
open scoped BigOperators

theorem betaKernel_nonneg {A k b : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hA : 1/k < A) (hbk : b ≤ 1/k) : 0 ≤ betaKernel A k b := by
  have h := betaWeight_nonneg hk (by norm_num : (0:ℝ)<1) hA hbk
  have he : betaKernel A k b = betaWeight A k 1 b/b := by
    dsimp [betaKernel,betaWeight]
    rw [mul_one,div_div,mul_comm (A-b) b]
  rw [he]
  exact div_nonneg h hb.le

theorem betaKernel_strictAnti {A k a b : ℝ} (hk : 0 < k) (ha : 0 < a)
    (hb : b ≤ 1/k) (hA : 1/k < A) : StrictAntiOn (betaKernel A k) (Icc a b) := by
  have hkA : 1 < k*A := by
    have := (div_lt_iff₀ hk).mp hA
    nlinarith
  intro c hc d hd hcd
  have hc0 := ha.trans_le hc.1
  have hfc := (strictAntiOn_betaWeight hkA (by norm_num : (0:ℝ)<1))
    (hc.2.trans_lt (hb.trans_lt hA)) (hd.2.trans_lt (hb.trans_lt hA)) hcd
  have hfd := betaWeight_nonneg hk (by norm_num : (0:ℝ)<1) hA (hd.2.trans hb)
  have he (t : ℝ) : betaKernel A k t = betaWeight A k 1 t/t := by
    dsimp [betaKernel,betaWeight]
    rw [mul_one,div_div,mul_comm (A-t) t]
  rw [he c,he d]
  exact (div_le_div_of_nonneg_left hfd hc0 hcd.le).trans_lt
    (div_lt_div_of_pos_right hfc hc0)

noncomputable def windowFirstArgument (w : SieveWindow) (b : ℝ) : ℝ := (w.τ-b)*w.k₁

theorem window_first_argument_endpoints {w : SieveWindow} (hw : WindowAdmissible w) :
    windowFirstArgument w w.b₀ = w.s-1 ∧ windowFirstArgument w w.b₃ = 3 := by
  constructor <;> dsimp [windowFirstArgument,SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃] <;>
    field_simp [hw.k₁_pos.ne'] <;> ring

theorem window_first_argument_bounds {w : SieveWindow} (hw : WindowAdmissible w)
    {b : ℝ} (hb : b ∈ Icc w.b₀ w.b₃) : windowFirstArgument w b ∈ Icc 3 4 := by
  have hends := window_first_argument_endpoints hw
  dsimp [windowFirstArgument] at *
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) hw.k₁_pos.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) hw.k₁_pos.le,hw.s_upper]

noncomputable def windowFirstKernel (w : SieveWindow) (b : ℝ) : ℝ :=
  2*sieveNumerator (windowFirstArgument w b)*betaKernel w.τ w.k₂ b

theorem window_first_kernel_continuous {w : SieveWindow} (hw : WindowAdmissible w) :
    ContinuousOn (windowFirstKernel w) (Icc w.b₀ w.b₃) := by
  have ha : ContinuousOn (windowFirstArgument w) (Icc w.b₀ w.b₃) :=
    (continuousOn_const.sub continuousOn_id).mul continuousOn_const
  have hn : ContinuousOn (fun b => sieveNumerator (windowFirstArgument w b))
      (Icc w.b₀ w.b₃) := by
    intro b hb
    exact (sieveNumerator_hasDerivAt (window_first_argument_bounds hw hb).1).continuousAt.comp_continuousWithinAt
      (ha b hb)
  exact (continuousOn_const.mul hn).mul
    (continuousOn_betaKernel (window_boundaries_positive hw).1
      (hw.three_lt_split.trans (hw.split_lt_end.trans hw.end_lt_tau)))

theorem window_first_kernel_strictAnti {w : SieveWindow} (hw : WindowAdmissible w) :
    StrictAntiOn (windowFirstKernel w) (Icc w.b₀ w.b₃) := by
  intro a ha b hb hab
  have hua := window_first_argument_bounds hw ha
  have hub := window_first_argument_bounds hw hb
  have hu : windowFirstArgument w b ≤ windowFirstArgument w a := by
    dsimp [windowFirstArgument]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hab.le w.τ) hw.k₁_pos.le
  have hn := sieveNumerator_strictMono.monotoneOn
    ⟨hub.1,by linarith [hub.2]⟩ ⟨hua.1,by linarith [hua.2]⟩ hu
  have hkb : w.b₃ ≤ 1/w.k₂ := (hw.three_lt_split.trans hw.split_lt_end).le
  have hk := betaKernel_strictAnti hw.k₂_pos (window_boundaries_positive hw).1 hkb
    hw.end_lt_tau ha hb hab
  have hka := betaKernel_nonneg hw.k₂_pos
    ((window_boundaries_positive hw).1.trans_le ha.1) hw.end_lt_tau (ha.2.trans hkb)
  have hnb := sieveNumerator_one_le hub.1
  dsimp [windowFirstKernel]
  exact (mul_lt_mul_of_pos_left hk
    (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hnb))).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) hka)

noncomputable def windowFirstStep (w : SieveWindow) : ℝ := (w.b₃-w.b₀)/180
noncomputable def windowFirstTerm (w : SieveWindow) (j : ℕ) : ℝ :=
  let b := gridPoint w.b₀ (windowFirstStep w) j
  windowFirstStep w*2*(1+sievePrimitiveUpper (windowFirstArgument w b-3))*
    betaKernel w.τ w.k₂ b
noncomputable def windowFirstSum (w : SieveWindow) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, windowFirstTerm w j

theorem window_first_grid_end (w : SieveWindow) :
    gridPoint w.b₀ (windowFirstStep w) 180 = w.b₃ := by
  norm_num [gridPoint,windowFirstStep]; ring

theorem window_first_grid_mem {w : SieveWindow} (hw : WindowAdmissible w)
    {j : ℕ} (hj : j < 180) : gridPoint w.b₀ (windowFirstStep w) j ∈ Icc w.b₀ w.b₃ := by
  have hδ : 0 < windowFirstStep w := by dsimp [windowFirstStep]; linarith [hw.first_lt_three]
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hjn : (j:ℝ) ≤ 180 := by exact_mod_cast hj.le
  have hmul := mul_le_mul_of_nonneg_right hjn hδ.le
  have hend := window_first_grid_end w
  dsimp [gridPoint] at *
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hj0 hδ.le)
  · exact (add_le_add_left hmul _).trans_eq hend

theorem window_first_integral_upper {w : SieveWindow} (hw : WindowAdmissible w) :
    (∫ b in w.b₀..w.b₃, windowFirstKernel w b) < windowFirstSum w 180 := by
  have hδ : 0 < windowFirstStep w := by dsimp [windowFirstStep]; linarith [hw.first_lt_three]
  have hc := window_first_kernel_continuous hw
  have hm := window_first_kernel_strictAnti hw
  rw [← window_first_grid_end w] at hc hm
  have h := (decreasing_grid_enclosure (by norm_num : 0 < (180:ℕ)) hδ hc hm).2
  rw [window_first_grid_end w] at h
  apply h.trans_le
  apply Finset.sum_le_sum
  intro j hj
  have hb := window_first_grid_mem hw (Finset.mem_range.mp hj)
  have hp := (sieveNumerator_polynomial_bounds (window_first_argument_bounds hw hb)).2
  have hk := betaKernel_nonneg hw.k₂_pos ((window_boundaries_positive hw).1.trans_le hb.1)
    hw.end_lt_tau (hb.2.trans (hw.three_lt_split.trans hw.split_lt_end).le)
  dsimp [windowFirstKernel,windowFirstTerm]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (show 0 ≤ windowFirstStep w*2 by positivity)) hk
  simpa only [mul_assoc] using hm

theorem windowFirstSum_step {w : SieveWindow} {n a b : ℕ}
    (ha : windowFirstSum w n ≤ (a:ℝ)/10^12)
    (hb : windowFirstTerm w n ≤ (b:ℝ)/10^12) :
    windowFirstSum w (n+1) ≤ ((a+b:ℕ):ℝ)/10^12 := by
  simp only [windowFirstSum,Finset.sum_range_succ] at ha ⊢
  push_cast
  linarith only [ha,hb]

end Subcubic
