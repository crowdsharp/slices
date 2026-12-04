import V6SquarefreeCenter
import JacobsthalFormal.ZetaSecondOrderContinuationV225
import JacobsthalFormal.ZetaCriticalStripZeroCountV225

namespace JacobsthalFormal.V6Transfer
open Set Metric
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- The adaptive truncation index; it grows with the height. -/
def adaptiveCutoff (t : ℝ) : ℕ := ⌊2*(|t|+5)/7⌋₊+1

def adaptiveOuterBoundAt (N : ℕ) (t : ℝ) : ℝ :=
  (|t|+5/2)*(2*Real.sqrt N-1)+Real.sqrt (N+1)+
    (|t|+5/2)/(2*Real.sqrt (N+1))+
    (|t|+5/2)*(|t|+7/2)*(|t|+9/2)/(18*(N:ℝ)^(3/2:ℝ))

def adaptiveOuterBound (t : ℝ) : ℝ := adaptiveOuterBoundAt (adaptiveCutoff t) t

theorem adaptiveCutoff_ge_two (t : ℝ) : 2≤adaptiveCutoff t := by
  have hf : 1≤⌊2*(|t|+5)/7⌋₊ := by
    apply Nat.le_floor
    have := abs_nonneg t
    linarith
  unfold adaptiveCutoff
  omega

theorem adaptiveCutoff_bounds (t : ℝ) :
    2*(|t|+5)/7 < adaptiveCutoff t ∧
    (adaptiveCutoff t:ℝ)≤(2*|t|+17)/7 := by
  have hpos : 0≤2*(|t|+5)/7 := by positivity
  have hl := Nat.lt_floor_add_one (2*(|t|+5)/7)
  have hu := Nat.floor_le hpos
  unfold adaptiveCutoff
  norm_num only [Nat.cast_add,Nat.cast_one]
  constructor
  · exact hl
  · linarith only [hu]

private theorem reciprocal_sqrt_step {x : ℝ} (hx : 0≤x) :
    1/Real.sqrt (x+1) ≤ 2*Real.sqrt (x+1)-2*Real.sqrt x := by
  have h0 : 0<Real.sqrt (x+1) := Real.sqrt_pos.mpr (by linarith)
  have hs0 := Real.sq_sqrt hx
  have hs1 := Real.sq_sqrt (show 0≤x+1 by linarith)
  apply (div_le_iff₀ h0).mpr
  nlinarith [sq_nonneg (Real.sqrt (x+1)-Real.sqrt x)]

theorem reciprocal_sqrt_sum {N : ℕ} (hN : 1≤N) :
    (∑ n ∈ Finset.range N,1/Real.sqrt ((n:ℝ)+1))≤2*Real.sqrt (N:ℝ)-1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hn : N=0
    · subst N;norm_num
    · have hN1 : 1≤N := by omega
      have hs := reciprocal_sqrt_step (show (0:ℝ)≤N by positivity)
      have hh := ih hN1
      rw [Finset.sum_range_succ]
      norm_num only [Nat.cast_add,Nat.cast_one]
      linarith only [hh,hs]

private theorem cpow_negative_norm_half {x : ℝ} (hx : 1≤x) {w : ℂ}
    (hw : (1/2:ℝ)≤w.re) : ‖(x:ℂ)^(-w)‖≤1/Real.sqrt x := by
  have hx0 : 0<x := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.neg_re]
  calc
    x^(-w.re)≤x^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = 1/Real.sqrt x := by rw [Real.rpow_neg hx0.le,←Real.sqrt_eq_rpow,one_div]

theorem zetaEulerApprox2_norm_half {N : ℕ} (hN : 1≤N) {w : ℂ}
    (hw : (1/2:ℝ)≤w.re) :
    ‖zetaEulerApprox2 N w‖≤‖w-1‖*(2*Real.sqrt (N:ℝ)-1)+
      Real.sqrt (N+1)+‖w-1‖/(2*Real.sqrt (N+1)) := by
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hsum : ‖∑ n ∈ Finset.range N,(n+1:ℂ)^(-w)‖≤2*Real.sqrt (N:ℝ)-1 := by
    apply (norm_sum_le _ _).trans
    apply le_trans (Finset.sum_le_sum (fun n _=>?_)) (reciprocal_sqrt_sum hN)
    simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using
      cpow_negative_norm_half (show (1:ℝ)≤(n:ℝ)+1 by have hnn : (0:ℝ)≤n := Nat.cast_nonneg n;linarith) hw
  have hpow : ‖(N+1:ℂ)^(1-w)‖≤Real.sqrt (N+1) := by
    have he : (N+1:ℂ)=((N+1:ℝ):ℂ) := by push_cast;rfl
    rw [he,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.sub_re,Complex.one_re,
      Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have htail := cpow_negative_norm_half (x:=(N:ℝ)+1) (by linarith) hw
  norm_num only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] at htail
  rw [zetaEulerCell2_partial_sum]
  have htri := (norm_add_le ((w-1)*(∑ n ∈ Finset.range N,(n+1:ℂ)^(-w))+
      (N+1:ℂ)^(1-w)) (((w-1)/2)*(N+1:ℂ)^(-w))).trans
    (add_le_add_right (norm_add_le _ _) _)
  norm_num [norm_mul,norm_div] at htri
  have hA := mul_le_mul_of_nonneg_left hsum (norm_nonneg (w-1))
  have hB := mul_le_mul_of_nonneg_left htail (show 0≤‖w-1‖/2 by positivity)
  have he : ‖w-1‖/2*(1/Real.sqrt (N+1))=‖w-1‖/(2*Real.sqrt (N+1)) := by ring
  rw [he] at hB
  linarith only [htri,hA,hB,hpow]

private theorem adaptive_disk_geometry (t : ℝ) {w : ℂ}
    (hw : w ∈ closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    (1/2:ℝ) ≤ w.re ∧ ‖w-1‖ ≤ |t|+5/2 ∧ ‖w‖ ≤ |t|+7/2 ∧ ‖w+1‖ ≤ |t|+9/2 := by
  have hd : ‖w-((2:ℂ)+Complex.I*t)‖ ≤ 3/2 := mem_closedBall_iff_norm.mp hw
  have hd' : ‖((2:ℂ)+Complex.I*t)-w‖ ≤ 3/2 := by simpa only [norm_sub_rev] using hd
  have hr := RCLike.re_le_norm (((2:ℂ)+Complex.I*t)-w)
  change (((2:ℂ)+Complex.I*t)-w).re ≤ ‖((2:ℂ)+Complex.I*t)-w‖ at hr
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    zero_mul, mul_zero, sub_zero, add_zero] at hr
  have hc0 : ‖(2:ℂ)+Complex.I*t‖ ≤ 2+|t| := by
    simpa using norm_add_le (2:ℂ) (Complex.I*t)
  have hc_m1 : ‖((2:ℂ)+Complex.I*t)-1‖ ≤ 1+|t| := by
    rw [show ((2:ℂ)+Complex.I*t)-1 = (1:ℂ)+Complex.I*t by ring]
    simpa using norm_add_le (1:ℂ) (Complex.I*t)
  have hc_p1 : ‖((2:ℂ)+Complex.I*t)+1‖ ≤ 3+|t| := by
    rw [show ((2:ℂ)+Complex.I*t)+1 = (3:ℂ)+Complex.I*t by ring]
    have h := norm_add_le (3:ℂ) (Complex.I*t)
    norm_num at h
    simpa using h
  have hn0 := norm_add_le (w-((2:ℂ)+Complex.I*t)) ((2:ℂ)+Complex.I*t)
  rw [sub_add_cancel] at hn0
  have hnm1 := norm_add_le (w-((2:ℂ)+Complex.I*t)) (((2:ℂ)+Complex.I*t)-1)
  rw [sub_add_sub_cancel] at hnm1
  have hnp1 := norm_add_le (w-((2:ℂ)+Complex.I*t)) (((2:ℂ)+Complex.I*t)+1)
  rw [show w-((2:ℂ)+Complex.I*t)+(((2:ℂ)+Complex.I*t)+1) = w+1 by ring] at hnp1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩


theorem zetaPoleRemoved_approx2_error_half {N : ℕ} (hN : 1≤N) {w : ℂ}
    (hw : (1/2:ℝ)≤w.re) :
    ‖zetaPoleRemoved w-zetaEulerApprox2 N w‖≤
      ‖w-1‖*‖w‖*‖w+1‖/(18*(N:ℝ)^(3/2:ℝ)) := by
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hp := Real.rpow_le_rpow_of_exponent_le hn (show (3/2:ℝ)≤w.re+1 by linarith)
  apply (zetaPoleRemoved_approx2_error hN (by linarith)).trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc
    18*(N:ℝ)^(3/2:ℝ)≤18*(N:ℝ)^(w.re+1) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Uniform finite-cutoff disk bound, later specialized at the adaptive index. -/
theorem zetaPoleRemoved_disk_upper_at {N : ℕ} (hN : 1≤N) (t : ℝ) {w : ℂ}
    (hw : w∈closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    ‖zetaPoleRemoved w‖≤adaptiveOuterBoundAt N t := by
  obtain ⟨hσ,h1,h2,h3⟩ := adaptive_disk_geometry t hw
  have ha := zetaEulerApprox2_norm_half hN hσ
  have he := zetaPoleRemoved_approx2_error_half hN hσ
  have ht := norm_add_le (zetaPoleRemoved w-zetaEulerApprox2 N w) (zetaEulerApprox2 N w)
  rw [sub_add_cancel] at ht
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hsqrt : 1≤Real.sqrt (N:ℝ) := by simpa using Real.sqrt_le_sqrt hn
  have hu : ‖w-1‖*(2*Real.sqrt (N:ℝ)-1)+Real.sqrt (N+1)+
      ‖w-1‖/(2*Real.sqrt (N+1))+
      ‖w-1‖*‖w‖*‖w+1‖/(18*(N:ℝ)^(3/2:ℝ))≤adaptiveOuterBoundAt N t := by
    unfold adaptiveOuterBoundAt
    gcongr
    linarith
  linarith only [ht,ha,he,hu]

/-- The actual adaptive continuation bound; the cutoff is never frozen. -/
theorem zetaPoleRemoved_disk_upper_adaptive (t : ℝ) {w : ℂ}
    (hw : w∈closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    ‖zetaPoleRemoved w‖≤adaptiveOuterBound t :=
  zetaPoleRemoved_disk_upper_at (by have := adaptiveCutoff_ge_two t;omega) t hw

end
end JacobsthalFormal.V6Transfer
