import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TwinJacobsthal.Pass103
open Set MeasureTheory
noncomputable section

/-- Extending the kernel by zero below 1 makes each method-of-steps integral
globally differentiable without changing the delay equation above 1. -/
def kernel (t : ℝ) := 2*(max (t-1) 0)^2/(max t 1)^3

def state (C : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => C
  | n+1 => fun u => C - ∫ t in (0:ℝ)..u, kernel t * state C n (t-1)

private theorem kernel_cont : Continuous kernel := by
  unfold kernel
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro t
    exact pow_ne_zero _ (ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le (le_max_right t 1)))

private theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun v => ∫ t in (0:ℝ)..v, f t) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem state_cont (C : ℝ) (n : ℕ) : Continuous (state C n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hf := kernel_cont.mul (ih.comp (continuous_id.sub (continuous_const (y:=(1:ℝ)))))
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (continuousAt_const.sub (primitive_deriv hf u).continuousAt)

theorem state_initial (C : ℝ) (n : ℕ) {u : ℝ} (hu : u≤1) : state C n u=C := by
  cases n with
  | zero => rfl
  | succ n =>
    have he := intervalIntegral.integral_congr (a:=(0:ℝ)) (b:=u) (g:=fun _ => (0:ℝ))
      (f:=fun t => kernel t*state C n (t-1)) (μ:=volume) (by
        intro t ht
        have ht' : t≤1 := ht.2.trans (max_le (by norm_num) hu)
        simp [kernel,max_eq_right (show t-1≤0 by linarith)])
    simp [state,he]

/-- Successive approximations agree on an additional unit interval at each iteration. -/
theorem stabilizes (C : ℝ) (n : ℕ) {u : ℝ} (hu : u≤(n:ℝ)+1) :
    state C (n+1) u = state C n u := by
  induction n generalizing u with
  | zero =>
    exact state_initial C 1 (by simpa using hu)
  | succ n ih =>
    unfold state
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    apply congrArg (fun x => kernel t*x)
    apply ih
    have H : t ≤ max 0 u := ht.2
    simp only [Nat.cast_succ] at hu
    have := H.trans (max_le (by positivity : (0:ℝ) ≤ (n:ℝ)+1+1) hu)
    linarith

def model (C u : ℝ) := state C 4 u*u^2

theorem state_deriv {C u : ℝ} (hu : u ∈ Ioo (1:ℝ) 5) :
    HasDerivAt (state C 4) (-2*model C (u-1)/u^3) u := by
  have hf := kernel_cont.mul ((state_cont C 3).comp (continuous_id.sub (continuous_const (y:=(1:ℝ)))))
  have h := (hasDerivAt_const u C).sub (primitive_deriv hf u)
  change HasDerivAt (state C 4) (0-kernel u*state C 3 (u-1)) u at h
  have eqn := stabilizes C 3 (u:=u-1) (by norm_num; linarith [hu.2])
  rw [←eqn] at h
  convert h using 1
  simp [kernel,model,max_eq_left (sub_nonneg.mpr hu.1.le),max_eq_left hu.1.le]
  <;> ring

end
end TwinJacobsthal.Pass103
