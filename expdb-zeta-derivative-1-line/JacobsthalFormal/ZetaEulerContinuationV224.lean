import JacobsthalFormal.ZetaEulerCellV224
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Analytic continuation of the convergent Euler-cell series to Re(s)>0,
identified with the actual zeta function after removal of its pole. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Filter
open scoped BigOperators Topology
noncomputable section

def zetaEulerRegularized (s : ℂ) : ℂ := 1+∑' n, zetaEulerCell n s

def zetaPoleRemoved : ℂ → ℂ := Function.update (fun s => (s-1)*riemannZeta s) 1 1

theorem zetaEulerRegularized_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaEulerRegularized s := by
  let U : Set ℂ := {w | s.re/2 < w.re ∧ ‖w‖ < ‖s‖+1 ∧ ‖w-1‖ < ‖s-1‖+1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const))
  have hsU : s ∈ U := by dsimp [U]; constructor <;> [linarith; constructor <;> linarith]
  have hsum : Summable (fun n : ℕ => (‖s-1‖+1)*(‖s‖+1)*(n+1:ℝ)^(-s.re/2-1)) := by
    have h : Summable (fun n : ℕ => (n+1:ℝ)^(-s.re/2-1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re/2-1 < -1))
    exact h.mul_left _
  have hb : ∀ n (w : ℂ), w ∈ U → ‖zetaEulerCell n w‖ ≤
      (‖s-1‖+1)*(‖s‖+1)*(n+1:ℝ)^(-s.re/2-1) := by
    intro n w hw
    have hp : 0 < w.re := by have := hw.1; dsimp [U] at hw; linarith
    apply (zetaEulerCell_norm_bound hp n).trans
    have hw1 := hw.1
    have hw2 := hw.2.1.le
    have hw3 := hw.2.2.le
    calc
      _ ≤ (‖s-1‖+1)*(‖s‖+1)*(n+1:ℝ)^(-w.re-1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hw3 hw2 (norm_nonneg _) (by positivity))
          (Real.rpow_nonneg (by positivity) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith)) (by positivity)
  have hd := Complex.differentiableOn_tsum_of_summable_norm hsum
    (fun n => (zetaEulerCell_differentiable n).differentiableOn) hU hb
  exact (differentiableAt_const (1:ℂ)).add (hd.differentiableAt (hU.mem_nhds hsU))

private theorem poleRemoved_differentiableAt_of_ne {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ zetaPoleRemoved s := by
  apply DifferentiableAt.congr_of_eventuallyEq
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs))
  filter_upwards [eventually_ne_nhds hs] with z hz
  exact Function.update_of_ne hz _ _

/-- The pole-removed function is analytic also at 1, using the proved residue. -/
theorem zetaPoleRemoved_differentiable : Differentiable ℂ zetaPoleRemoved := by
  intro s
  by_cases hs : s = 1
  · subst s
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (f := zetaPoleRemoved) ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact poleRemoved_differentiableAt_of_ne hz
    · simpa only [zetaPoleRemoved, continuousAt_update_same] using riemannZeta_residue_one
  · exact poleRemoved_differentiableAt_of_ne hs

/-- Finite telescoping identity, valid at every complex exponent. -/
theorem zetaEulerCell_partial_sum (N : ℕ) (s : ℂ) :
    1+∑ n ∈ Finset.range N, zetaEulerCell n s =
      (s-1)*(∑ n ∈ Finset.range N, (n+1:ℂ)^(-s))+(N+1:ℂ)^(1-s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [← add_assoc, ih]
    simp only [zetaEulerCell, Nat.cast_add, Nat.cast_one]
    have he : (N:ℂ)+1+1 = N+2 := by ring
    rw [he]
    ring

/-- Identification in the half-plane of absolute Dirichlet convergence. -/
theorem zetaEulerRegularized_eq_right {s : ℂ} (hs : 1 < s.re) :
    zetaEulerRegularized s = zetaPoleRemoved s := by
  have hs0 : 0 < s.re := by linarith
  have hpow : Tendsto (fun N : ℕ => (N+1:ℂ)^(1-s)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun N : ℕ => (N+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp ht
    convert h using 1
    ext N
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      Complex.sub_re, Complex.one_re, neg_sub, Function.comp_apply] using
      Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ) < N+1 by positivity) (1-s)
  have hsum : Summable (fun n : ℕ => (n+1:ℂ)^(-s)) := by
    have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa only [Nat.cast_add, Nat.cast_one, one_div, ← Complex.cpow_neg] using h
  have hval : (∑' n : ℕ, (n+1:ℂ)^(-s)) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp only [one_div, Complex.cpow_neg]
  have hlim := (hsum.hasSum.tendsto_sum_nat.const_mul (s-1)).add hpow
  rw [hval, add_zero] at hlim
  have hleft := (zetaEulerCell_summable hs0).hasSum.tendsto_sum_nat.const_add 1
  have he := tendsto_nhds_unique hleft
    (hlim.congr' (Eventually.of_forall (fun N => (zetaEulerCell_partial_sum N s).symm)))
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  simpa only [zetaEulerRegularized, zetaPoleRemoved, Function.update_of_ne hne] using he

/-- The series represents the actual pole-removed zeta function on Re(s)>0. -/
theorem zetaEulerRegularized_eq_poleRemoved {s : ℂ} (hs : 0 < s.re) :
    zetaEulerRegularized s = zetaPoleRemoved s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ zetaEulerRegularized U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact fun z hz => (zetaEulerRegularized_differentiableAt hz).differentiableWithinAt
  have hB : AnalyticOnNhd ℂ zetaPoleRemoved U := fun z _ => zetaPoleRemoved_differentiable.analyticAt z
  have hconn : IsPreconnected U := by
    exact ((convex_Ioi (0:ℝ)).linear_preimage Complex.reLm).isPreconnected
  have hU₁ : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have he : zetaEulerRegularized =ᶠ[𝓝 (2:ℂ)] zetaPoleRemoved := by
    filter_upwards [hU₁.mem_nhds
      (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact zetaEulerRegularized_eq_right hz
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconn (by norm_num [U] : (2:ℂ) ∈ U) he hs

end
end JacobsthalFormal
