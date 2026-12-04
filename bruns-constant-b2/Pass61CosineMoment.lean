import Pass61ProfileMoments
import Pass44TrigTaylor

namespace TwinBrunSieve.Certificate61
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate58 Certificate59 Certificate60

/-- A globally valid upper Taylor bound, extracted from the previously verified remainder. -/
theorem cosine_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1-x^2/2+x^4/24 := by
  rcases eq_or_lt_of_le hx with hz|hp
  · subst x; norm_num
  have h := (abs_le.mp (Certificate44.cos_taylor_error 3 hp)).2
  norm_num [Certificate44.cosTaylor,Certificate44.trigCoeff,Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem cosine_square_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    (Real.cos x)^2 ≤ 1-x^2+x^4/3 := by
  have h := cosine_le_quartic (x := 2*x) (by linarith)
  rw [Real.cos_two_mul] at h
  nlinarith

theorem triangle_quartic_integral (k : ℝ) :
    (∫ v in (0 : ℝ)..1, (1-v)^2*(1-(k*v)^2+(k*v)^4/3)) =
      1/3-k^2/30+k^4/315 := by
  have hg : Continuous (fun v : ℝ => (1-v)^2*(1-(k*v)^2+(k*v)^4/3)) := by fun_prop
  have hd (v : ℝ) :
      HasDerivAt (fun u : ℝ => u-u^2+u^3/3-
        k^2*(u^3/3-u^4/2+u^5/5)+(k^4/3)*(u^5/5-u^6/3+u^7/7))
        ((1-v)^2*(1-(k*v)^2+(k*v)^4/3)) v := by
    have h0 := ((hasDerivAt_id v).sub ((hasDerivAt_id v).pow 2)).add
      (((hasDerivAt_id v).pow 3).div_const 3)
    have h2 := ((((hasDerivAt_id v).pow 3).div_const 3).sub
      (((hasDerivAt_id v).pow 4).div_const 2)).add (((hasDerivAt_id v).pow 5).div_const 5)
    have h4 := ((((hasDerivAt_id v).pow 5).div_const 5).sub
      (((hasDerivAt_id v).pow 6).div_const 3)).add (((hasDerivAt_id v).pow 7).div_const 7)
    convert (h0.sub (h2.const_mul (k^2))).add (h4.const_mul (k^4/3)) using 1
    <;> dsimp only [id_eq] <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hg.intervalIntegrable (μ := volume) 0 1)
  convert h using 1 <;> norm_num <;> ring

/-- The cosine factor supplies a negative quadratic correction to the triangle energy. -/
theorem triangleEnergy_le_quartic {ell : ℝ} (hell : 0 ≤ ell) :
    triangleEnergy ell ≤ 1/3-Real.pi^2*ell^2/30+Real.pi^4*ell^4/315 := by
  have hg : Continuous (fun v : ℝ => (1-v)^2*(1-(Real.pi*ell*v)^2+(Real.pi*ell*v)^4/3)) := by fun_prop
  have h := intervalIntegral.integral_mono_on zero_le_one (trianglePart_sq_intervalIntegrable ell)
    (hg.intervalIntegrable (μ := volume) 0 1) (by
      intro v hv
      dsimp only [trianglePart]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (cosine_square_le_quartic (mul_nonneg (mul_nonneg Real.pi_pos.le hell) hv.1)) (sq_nonneg (1-v)))
  rw [triangle_quartic_integral] at h
  change triangleEnergy ell ≤ _ at h
  convert h using 1 <;> ring

end TwinBrunSieve.Certificate61
