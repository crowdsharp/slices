import TwinBrunSieve.GammaEnclosure

/-! Elementary local remainder estimates for accelerated logarithmic harmonic
sums. All comparisons are proved by differentiation on a compact interval. -/
namespace TwinBrunSieve
set_option maxHeartbeats 2000000

/-- A reusable finite-interval derivative comparison. -/
theorem nonneg_of_derivative_from_zero {f d : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hz : f 0 = 0) (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt f (d t) t)
    (hn : ∀ t ∈ Set.Icc 0 T, 0 ≤ d t) : 0 ≤ f T := by
  have hm : MonotoneOn f (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ⟨ht.1.le,ht.2.le⟩).deriv]
      exact hn t ⟨ht.1.le,ht.2.le⟩
  have h := hm ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT
  simpa [hz] using h

theorem gammaErrorUpper_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gammaErrorUpper t := by
  rcases ht.eq_or_lt with h | h
  · subst t; norm_num [gammaErrorUpper,gammaStep]
  · exact (gammaErrorUpper_pos h).le

theorem gammaErrorUpper_fifth_bound {t : ℝ} (ht : 0 ≤ t) :
    gammaErrorUpper t ≤ t^5/30 := by
  have hd : ∀ z ∈ Set.Icc 0 t,
      HasDerivAt (fun z : ℝ => z^5/30-gammaErrorUpper z)
        (z^5*(z^2+3*z+3)/(6*(1+z)^3)) z := by
    intro z hz
    have hn : 1+z ≠ 0 := by linarith [hz.1]
    convert (((hasDerivAt_id z).pow 5).div_const 30).sub (gammaErrorUpper_deriv hz.1) using 1
    field_simp
    <;> ring
  have h := nonneg_of_derivative_from_zero ht
    (by norm_num [gammaErrorUpper,gammaStep]) hd (by intro z hz; have hz0 := hz.1; positivity)
  linarith

noncomputable def stieltjesLocalB (t : ℝ) : ℝ :=
  Real.log (1+t)*t/(2*(1+t))-(Real.log (1+t))^2/2-
    t^2/(12*(1+t)^2)+Real.log (1+t)*t^2/(12*(1+t)^2)+t^2/12

noncomputable def stieltjesLocalBDeriv (t : ℝ) : ℝ :=
  t^4*(18*t^2+44*t+25)/(72*(1+t)^5)-
    (12*t^2+16*t+6)*gammaErrorUpper t/(12*(1+t)^3)

theorem stieltjesLocalB_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt stieltjesLocalB (stieltjesLocalBDeriv t) t := by
  have hn : 1+t ≠ 0 := by linarith
  have hi := hasDerivAt_id t
  have hl := (hi.const_add 1).log hn
  have h1 := (hl.mul hi).div (((hi.const_add 1).const_mul 2)) (by positivity)
  have h2 := (hl.pow 2).div_const 2
  have h3 := (hi.pow 2).div (((hi.const_add 1).pow 2).const_mul 12) (by positivity)
  have h4 := (hl.mul (hi.pow 2)).div (((hi.const_add 1).pow 2).const_mul 12) (by positivity)
  convert (((h1.sub h2).sub h3).add h4).add ((hi.pow 2).div_const 12) using 1
  unfold stieltjesLocalBDeriv gammaErrorUpper gammaStep
  field_simp
  <;> ring

theorem stieltjesLocalBDeriv_nonneg {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ stieltjesLocalBDeriv t := by
  have hn : 1+t ≠ 0 := by linarith
  have h3 : t^3 ≤ t := pow_le_of_le_one ht h1 (by decide)
  have h4 : t^4 ≤ t := pow_le_of_le_one ht h1 (by decide)
  have h5 : t^5 ≤ t := pow_le_of_le_one ht h1 (by decide)
  have hp : 0 ≤ 125+214*t+62*t^2-50*t^3-40*t^4-12*t^5 := by nlinarith [sq_nonneg t]
  have he : t^4*(125+214*t+62*t^2-50*t^3-40*t^4-12*t^5)/(360*(1+t)^5) =
      t^4*(18*t^2+44*t+25)/(72*(1+t)^5)-
        (12*t^2+16*t+6)*(t^5/30)/(12*(1+t)^3) := by field_simp; ring
  calc
    0 ≤ t^4*(125+214*t+62*t^2-50*t^3-40*t^4-12*t^5)/(360*(1+t)^5) := by positivity
    _ = _ := he
    _ ≤ stieltjesLocalBDeriv t := by
      unfold stieltjesLocalBDeriv
      gcongr
      exact gammaErrorUpper_fifth_bound ht

theorem stieltjesLocalBDeriv_upper {t : ℝ} (ht : 0 ≤ t) :
    stieltjesLocalBDeriv t ≤ (5/12)*t^4 := by
  have hn : 1+t ≠ 0 := by linarith
  have he : (5/12)*t^4-t^4*(18*t^2+44*t+25)/(72*(1+t)^5) =
      t^4*(30*t^5+150*t^4+300*t^3+282*t^2+106*t+5)/(72*(1+t)^5) := by
    field_simp; ring
  have hp : 0 ≤ t^4*(30*t^5+150*t^4+300*t^3+282*t^2+106*t+5)/(72*(1+t)^5) := by positivity
  have hA := gammaErrorUpper_nonneg ht
  have hc : 0 ≤ (12*t^2+16*t+6)*gammaErrorUpper t/(12*(1+t)^3) := by positivity
  unfold stieltjesLocalBDeriv
  linarith

theorem stieltjesLocalB_nonneg {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ stieltjesLocalB t :=
  nonneg_of_derivative_from_zero ht (by norm_num [stieltjesLocalB])
    (fun z hz => stieltjesLocalB_deriv hz.1)
    (fun z hz => stieltjesLocalBDeriv_nonneg hz.1 (hz.2.trans h1))

theorem stieltjesLocalB_fifth_bound {t : ℝ} (ht : 0 ≤ t) :
    stieltjesLocalB t ≤ t^5/12 := by
  have hd : ∀ z ∈ Set.Icc 0 t,
      HasDerivAt (fun z => z^5/12-stieltjesLocalB z)
        ((5/12)*z^4-stieltjesLocalBDeriv z) z := by
    intro z hz
    convert (((hasDerivAt_id z).pow 5).div_const 12).sub (stieltjesLocalB_deriv hz.1) using 1
    simp only [id_eq]
    ring
  have h := nonneg_of_derivative_from_zero ht (by norm_num [stieltjesLocalB]) hd
    (fun z hz => sub_nonneg.mpr (stieltjesLocalBDeriv_upper hz.1))
  linarith

end TwinBrunSieve
