import Pass50SincKernel

namespace TwinBrunSieve.Certificate50
open Set Filter Topology MeasureTheory
open Certificate48 Certificate49

theorem sincSquare_shift_of_pos {x : ℝ} (hx : 0 < x) :
    sincSquare (x+1) = (Real.sin (Real.pi*x))^2/(Real.pi^2*(x+1)^2) := by
  rw [sincSquare_of_ne (ne_of_gt (by linarith : 0 < x+1)),
    show Real.pi*(x+1) = Real.pi*x+Real.pi by ring,Real.sin_add_pi,neg_sq]

theorem signPrimitive_step_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ signPrimitive (x+1)-signPrimitive x ∧
      signPrimitive (x+1)-signPrimitive x ≤ sincSquare x-sincSquare (x+1) := by
  constructor
  · rw [signPrimitive_increment_formula hx]; positivity
  · apply sub_nonneg.mp
    have hx0 := ne_of_gt hx
    have hx1 : x+1 ≠ 0 := ne_of_gt (by linarith : 0 < x+1)
    have he : sincSquare x-sincSquare (x+1)-(signPrimitive (x+1)-signPrimitive x) =
        2*x*(Real.sin (Real.pi*x))^2/(Real.pi^2*x^2*(x+1)^2) := by
      rw [sincSquare_of_ne hx0,sincSquare_shift_of_pos hx,signPrimitive_increment_formula hx]
      field_simp
      ring
    rw [he]
    positivity

/-- The sharp upper envelope telescopes along integer translates of any positive point. -/
theorem signPrimitive_grid_bounds {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ signPrimitive (x+n)-signPrimitive x ∧
      signPrimitive (x+n)-signPrimitive x ≤ sincSquare x-sincSquare (x+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := signPrimitive_step_bounds (show 0 < x+(n : ℝ) by positivity)
    simp only [Nat.cast_succ,← add_assoc]
    constructor <;> linarith [ih.1,ih.2,hs.1,hs.2]

theorem signPrimitive_grid_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => signPrimitive (x+n)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => x+(n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hn.eventually (eventually_ge_atTop (b-x))] with n hn'
    linarith
  exact signPrimitive_tendsto_atTop.comp ht

/-- The actual primitive lies below +1 by at most the squared-sinc error kernel. -/
theorem signPrimitive_positive_error_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ 1-signPrimitive x ∧ 1-signPrimitive x ≤ sincSquare x := by
  have ht := (signPrimitive_grid_tendsto x).sub_const (signPrimitive x)
  constructor
  · exact ge_of_tendsto' ht (fun n => (signPrimitive_grid_bounds hx n).1)
  · apply le_of_tendsto' ht
    intro n
    have h := (signPrimitive_grid_bounds hx n).2
    linarith [sincSquare_nonneg (x+n)]

/-- The sharp sign-approximation inequality, including the continuous sinc value at zero. -/
theorem sharp_sign_approximation (x : ℝ) :
    |Real.sign x-signPrimitive x| ≤ sincSquare x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h := signPrimitive_positive_error_bounds (neg_pos.mpr hx)
    rw [signPrimitive_odd,sincSquare_even] at h
    rw [Real.sign_of_neg hx,abs_of_nonpos (by linarith [h.1] : (-1)-signPrimitive x ≤ 0)]
    linarith [h.2]
  · subst x
    simp [Real.sign_zero,signPrimitive_zero,sincSquare_zero]
  · have h := signPrimitive_positive_error_bounds hx
    rw [Real.sign_of_pos hx,abs_of_nonneg h.1]
    exact h.2

theorem signPrimitive_mem_Icc_nonneg {x : ℝ} (hx : 0 ≤ x) :
    signPrimitive x ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x; simp [signPrimitive_zero]
  · have hb := signPrimitive_positive_error_bounds h
    constructor <;> nlinarith [hb.1,hb.2,sincSquare_le_one x]

/-- The one-sided majorant dominates +1 on the closed nonnegative half-line. -/
theorem signPrimitive_add_sincSquare_ge_one {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ signPrimitive x+sincSquare x := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x; simp [signPrimitive_zero,sincSquare_zero]
  · have hb := signPrimitive_positive_error_bounds h
    linarith [hb.2]

end TwinBrunSieve.Certificate50
