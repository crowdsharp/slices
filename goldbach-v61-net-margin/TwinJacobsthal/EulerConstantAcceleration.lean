import TwinJacobsthal.QLinearCoefficientNumerics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- The trapezoidal bound for a logarithmic increment. -/
theorem log_ratio_le_trapezoid {x : ℝ} (hx : 0<x) :
    Real.log ((x+1)/x)≤1/(2*x)+1/(2*(x+1)) := by
  have hpos : 0<(x+1)/x := div_pos (by linarith) hx
  have hlog : 0≤Real.log ((x+1)/x) := Real.log_nonneg (by
    apply (one_le_div hx).mpr; linarith)
  have h := Real.self_le_sinh_iff.mpr hlog
  rw [Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos] at h
  convert h using 1 <;> field_simp <;> ring

/-- Quadratic lower bound for a positive logarithmic increment. -/
theorem quadratic_le_log_one_add {t : ℝ} (ht : 0≤t) :
    t-t^2/2≤Real.log (1+t) := by
  let f : ℝ → ℝ := fun x => Real.log (1+x)-x+x^2/2
  have hd (x : ℝ) (hx : x∈Set.Ici (0:ℝ)) :
      HasDerivAt f ((1+x)⁻¹-1+x) x := by
    have hp : 1+x≠0 := by have : 0≤x := hx; linarith
    convert (((Real.hasDerivAt_log hp).comp x ((hasDerivAt_id x).const_add 1)).sub
      (hasDerivAt_id x)).add (((hasDerivAt_id x).pow 2).div_const 2) using 1 <;>
      dsimp [f] <;> ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx0 : 0≤x := interior_subset hx
      have he : (1+x)⁻¹-1+x=x^2/(1+x) := by
        field_simp; ring
      rw [he]
      positivity
  have h := hm (show (0:ℝ)∈Set.Ici 0 by simp) ht ht
  dsimp [f] at h
  simp only [add_zero, Real.log_one, sub_zero, zero_pow (by decide : (2:ℕ)≠0), zero_div] at h
  linarith

/-- The harmonic approximation with its first-order error removed. -/
def acceleratedEulerLower (n : ℕ) : ℝ :=
  (harmonic (n+1):ℝ)-Real.log (n+1)-1/(2*(n+1))
def acceleratedEulerUpper (n : ℕ) : ℝ :=
  acceleratedEulerLower n+1/(2*(n+1)^2)

theorem acceleratedEulerLower_step (n : ℕ) :
    acceleratedEulerLower (n+1)-acceleratedEulerLower n=
      1/(2*((n:ℝ)+1))+1/(2*((n:ℝ)+2))-
        Real.log (((n:ℝ)+2)/((n:ℝ)+1)) := by
  unfold acceleratedEulerLower
  rw [harmonic_succ, Rat.cast_add]
  simp only [Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
    Rat.cast_add, Rat.cast_one]
  rw [Real.log_div (by positivity) (by positivity)]
  field_simp
  ring

theorem acceleratedEulerLower_monotone : Monotone acceleratedEulerLower := by
  apply monotone_nat_of_le_succ
  intro n
  have h := log_ratio_le_trapezoid (x:=(n:ℝ)+1) (by positivity)
  have he := acceleratedEulerLower_step n
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring] at h
  linarith

theorem acceleratedEulerUpper_antitone : Antitone acceleratedEulerUpper := by
  apply antitone_nat_of_succ_le
  intro n
  have hx : 0<(n:ℝ)+1 := by positivity
  have hl := quadratic_le_log_one_add (t:=1/((n:ℝ)+1)) (by positivity)
  rw [show 1+1/((n:ℝ)+1)=((n:ℝ)+2)/((n:ℝ)+1) by field_simp; ring] at hl
  have he := acceleratedEulerLower_step n
  have hr : 1/(2*((n:ℝ)+1))+1/(2*((n:ℝ)+2))-
      (1/((n:ℝ)+1)-(1/((n:ℝ)+1))^2/2)≤
        1/(2*((n:ℝ)+1)^2)-1/(2*((n:ℝ)+2)^2) := by
    have hid : 1/(2*((n:ℝ)+1)^2)-1/(2*((n:ℝ)+2)^2)-
        (1/(2*((n:ℝ)+1))+1/(2*((n:ℝ)+2))-
          (1/((n:ℝ)+1)-(1/((n:ℝ)+1))^2/2)) =
        1/(2*((n:ℝ)+1)*((n:ℝ)+2)^2) := by
      field_simp
      ring
    have hp : 0≤1/(2*((n:ℝ)+1)*((n:ℝ)+2)^2) := by positivity
    linarith
  unfold acceleratedEulerUpper
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
  linarith

theorem acceleratedEulerLower_tendsto :
    Tendsto acceleratedEulerLower atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).sub
    (((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (hn.const_mul_atTop (by norm_num : (0:ℝ)<2))))
  change Tendsto (fun n : ℕ => (harmonic (n+1):ℝ)-Real.log ((n:ℝ)+1)-1/(2*((n:ℝ)+1))) atTop _
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, sub_zero] using h

theorem acceleratedEulerUpper_tendsto :
    Tendsto acceleratedEulerUpper atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h := acceleratedEulerLower_tendsto.add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ((hn.atTop_mul_atTop₀ hn).const_mul_atTop
      (by norm_num : (0:ℝ)<2)))
  change Tendsto (fun n : ℕ => acceleratedEulerLower n+1/(2*((n:ℝ)+1)^2)) atTop _
  simpa only [pow_two, add_zero] using h

/-- A fully explicit error of order n⁻² for the accelerated harmonic approximation. -/
theorem eulerMascheroniConstant_accelerated_bounds (n : ℕ) :
    acceleratedEulerLower n≤Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant≤acceleratedEulerUpper n :=
  ⟨acceleratedEulerLower_monotone.ge_of_tendsto acceleratedEulerLower_tendsto n,
    acceleratedEulerUpper_antitone.le_of_tendsto acceleratedEulerUpper_tendsto n⟩

end
end TwinJacobsthal
