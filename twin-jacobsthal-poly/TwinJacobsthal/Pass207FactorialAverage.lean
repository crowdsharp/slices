import TwinJacobsthal.Pass173PrimeLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace TwinJacobsthal.Pass207
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

/-- The first-power rounding factor after averaging consecutive factorials. -/
noncomputable def smoothWeight (N p : ℕ) : ℝ :=
  1-((N%p:ℕ):ℝ)/N*(1-((N%p:ℕ):ℝ)/p)

private theorem floor_triangle (d : ℕ) (hd : 0<d) (N : ℕ) :
    2*(∑ m ∈ Finset.range N, ((m/d:ℕ):ℝ)) =
      ((N/d:ℕ):ℝ)*((N:ℝ)+((N%d:ℕ):ℝ)-d) := by
  induction N with
  | zero => simp
  | succ N ih =>
    let u := N/d
    let r := N%d
    have hN : r+d*u=N := Nat.mod_add_div N d
    have hR : r<d := Nat.mod_lt N hd
    have hReal : (r:ℝ)+(d:ℝ)*(u:ℝ)=N := by exact_mod_cast hN
    rw [Finset.sum_range_succ,mul_add,ih]
    change (u:ℝ)*((N:ℝ)+(r:ℝ)-d)+2*(u:ℝ) =
      (((N+1)/d:ℕ):ℝ)*(((N+1:ℕ):ℝ)+(((N+1)%d:ℕ):ℝ)-d)
    by_cases h : r+1<d
    · have hu : (N+1)/d=u := Nat.div_eq_of_lt_le
        (by rw [Nat.mul_comm u d]; omega)
        (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm u d]; omega)
      have hr : (N+1)%d=r+1 := by
        have hn := Nat.mod_add_div (N+1) d
        rw [hu] at hn
        omega
      rw [hu,hr]
      push_cast
      ring
    · have hu : (N+1)/d=u+1 := Nat.div_eq_of_lt_le
        (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm u d]; omega)
        (by rw [show u+1+1=u+2 by omega,Nat.add_mul,Nat.mul_comm u d]; omega)
      have hr : (N+1)%d=0 := by
        have hn := Nat.mod_add_div (N+1) d
        rw [hu,Nat.mul_succ] at hn
        omega
      have hr' : (r:ℝ)+1=d := by exact_mod_cast (show r+1=d by omega)
      rw [hu,hr]
      push_cast
      rw [← hReal,← hr']
      ring

/-- The exact triangular floor sum retains a continuous correction in the
fractional part of `N / p`. -/
theorem twice_sum_div (N p : ℕ) (hN : 0<N) (hp : 0<p) :
    2*(∑ m ∈ Finset.range N, ((m/p:ℕ):ℝ)) = (N:ℝ)^2/p-(N:ℝ)*smoothWeight N p := by
  rw [floor_triangle p hp]
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hEq : (((N%p:ℕ):ℝ)+(p:ℝ)*((N/p:ℕ):ℝ))=N := by exact_mod_cast Nat.mod_add_div N p
  unfold smoothWeight
  field_simp [hpR.ne',hNR.ne']
  rw [← hEq]
  ring

noncomputable def factorialSum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range N, Real.log (m.factorial:ℝ)

private noncomputable def primitive (x : ℝ) : ℝ := x^2*Real.log x/2-3*x^2/4

private theorem deriv_primitive {x : ℝ} (hx : 0<x) :
    HasDerivAt primitive (x*Real.log x-x) x := by
  have h := ((((hasDerivAt_id x).pow 2).mul (Real.hasDerivAt_log hx.ne')).div_const 2).sub
    ((((hasDerivAt_id x).pow 2).const_mul 3).div_const 4)
  convert h using 1
  norm_num [id]
  field_simp [hx.ne']
  ring

private theorem primitive_difference {x : ℝ} (hx : 1≤x) :
    x*Real.log x-x≤primitive (x+1)-primitive x ∧
      primitive (x+1)-primitive x≤(x+1)*Real.log (x+1)-(x+1) := by
  have hcont : ContinuousOn primitive (Set.Icc x (x+1)) := by
    intro y hy
    exact (deriv_primitive (show 0<y by linarith only [hy.1,hx])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ primitive (Set.Ioo x (x+1)) := by
    intro y hy
    exact (deriv_primitive (show 0<y by linarith only [hy.1,hx])).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc,hm⟩ := exists_deriv_eq_slope primitive (show x<x+1 by linarith) hcont hdiff
  rw [(deriv_primitive (show 0<c by linarith only [hc.1,hx])).deriv,
    show x+1-x=1 by ring, div_one] at hm
  have hmono {a b : ℝ} (ha : 1≤a) (hab : a≤b) : a*Real.log a-a≤b*Real.log b-b := by
    have ha₀ := zero_lt_one.trans_le ha
    have hb₀ := ha₀.trans_le hab
    have hh := Real.one_sub_inv_le_log_of_pos (div_pos hb₀ ha₀)
    rw [Real.log_div hb₀.ne' ha₀.ne',inv_div] at hh
    have hp := mul_le_mul_of_nonneg_right hh hb₀.le
    have he : (1-a/b)*b=b-a := by field_simp
    rw [he] at hp
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)]
  have hc' : 1≤c := hx.trans hc.1.le
  exact ⟨(hmono hx hc.1.le).trans_eq hm,(hm.symm.le.trans (hmono hc' hc.2.le))⟩

/-- An explicit error envelope for the averaged factorial sum. -/
theorem factorial_sum_bounds {N : ℕ} (hN : 1≤N) :
    |factorialSum N-primitive N| ≤ 2*(N:ℝ)*(Real.log N+1) := by
  induction N,hN using Nat.le_induction with
  | base => norm_num [factorialSum,primitive,abs_of_nonneg]
  | succ N hN ih =>
    have hR : (1:ℝ)≤N := by exact_mod_cast hN
    have h₀ : (0:ℝ)<N := zero_lt_one.trans_le hR
    have h₁ : (0:ℝ)<(N:ℝ)+1 := by positivity
    have hl := Real.log_le_log h₀ (show (N:ℝ)≤(N:ℝ)+1 by linarith)
    have hlog := Real.log_le_sub_one_of_pos (div_pos h₁ h₀)
    rw [Real.log_div h₁.ne' h₀.ne',show ((N:ℝ)+1)/N-1=1/N by field_simp] at hlog
    have hs := (le_div_iff₀ h₀).mp hlog
    have hs' := mul_le_mul_of_nonneg_left hl h₀.le
    have hB := primitive_difference hR
    have hF₁ := log_factorial_lower hN
    have hF₂ := Pass173.logfac_upper hN
    obtain ⟨ha,hb⟩ := abs_le.mp ih
    rw [factorialSum,Finset.sum_range_succ,← factorialSum,Nat.cast_succ,abs_le]
    have hnlog := Real.log_nonneg hR
    exact ⟨by nlinarith only [ha,hB.2,hF₁,hs,hs',hnlog,hl],
      by nlinarith only [hb,hB.1,hF₂,hs',hnlog,hl]⟩

/-- Multiplying the average by two leaves the leading constant `3/2`. -/
theorem twice_factorial_sum_bounds {N : ℕ} (hN : 1≤N) :
    |2*factorialSum N-(N:ℝ)^2*(Real.log N-3/2)| ≤ 4*(N:ℝ)*(Real.log N+1) := by
  have h := factorial_sum_bounds hN
  rw [show 2*factorialSum N-(N:ℝ)^2*(Real.log N-3/2)=
    2*(factorialSum N-primitive N) by unfold primitive; ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith only [h]

end
end TwinJacobsthal.Pass207
